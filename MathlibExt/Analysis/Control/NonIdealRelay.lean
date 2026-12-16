/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.Monotone

/-!
# The non-ideal relay

A **non-ideal relay** with thresholds `α < β` is the simplest hysteresis operator. It maps a real
input `u(t)`, `t ≥ 0`, to an output that is either on or off. The output switches on when the
input reaches the upper threshold `β`, switches off when the input falls to the lower threshold
`α`, and keeps its value while the input stays strictly between the thresholds. Before any
threshold is reached the output is the initial state `r₀`.

`IsOn α β r₀ u t` says that the output is on at time `t`: either there is a time `t₁ ∈ [0, t]`
with `u t₁ ≥ β` after which the input stays above `α` on `(t₁, t]`, or the initial state is on
and the input stays above `α` on all of `[0, t]`.

## Main results

* `isOn_of_le`, `not_isOn_of_le`: the output is on whenever `u t ≥ β`, and off whenever
  `u t ≤ α`.
* `IsOn.of_forall_lt`, `not_isOn_of_forall_lt`: an on output stays on while the input stays
  above `α`, and an off output stays off while the input stays below `β`.
* `isOn_zero_iff`, `isOn_const_iff`: the output at time `0`, and the output for a constant input.
* `not_isOn_iff`: for a continuous input, the output is off exactly when either the input was at
  most `α` at some time `t₁ ∈ [0, t]` and has stayed below `β` on `(t₁, t]`, or the initial state
  is off and the input has stayed below `β` on `[0, t]`. With initial state off, this is the
  two-threshold switching rule (7) of Rachinskii and Rouf (2021).
* `eventually_isOn_iff`: for an input that is continuous from the right, the output is
  continuous from the right.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace MathlibExt.Analysis.Control.NonIdealRelay

/-- **Output of a non-ideal relay.** For thresholds `α < β`, an initial state `r₀` and an input
`u`, `IsOn α β r₀ u t` says that the output is on at time `t`: either there is a time
`t₁ ∈ [0, t]` with `β ≤ u t₁` such that `α < u τ` for all `τ ∈ (t₁, t]`, or `r₀ = true` and
`α < u τ` for all `τ ∈ [0, t]`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
def IsOn (α β : ℝ) (r₀ : Bool) (u : ℝ → ℝ) (t : ℝ) : Prop :=
  (∃ t₁ ∈ Icc 0 t, β ≤ u t₁ ∧ ∀ τ ∈ Ioc t₁ t, α < u τ) ∨
    (r₀ = true ∧ ∀ τ ∈ Icc 0 t, α < u τ)

variable {α β : ℝ} {r₀ : Bool} {u : ℝ → ℝ} {s t : ℝ}

/-- **The relay is on at the upper threshold.** If `t ≥ 0` and `β ≤ u t`, the output is on at
time `t`, whatever the initial state.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem isOn_of_le (ht : 0 ≤ t) (h : β ≤ u t) : IsOn α β r₀ u t :=
  Or.inl ⟨t, ⟨ht, le_rfl⟩, h, fun _ hτ => absurd hτ.2 (not_le.2 hτ.1)⟩

/-- **An on relay sees an input above the lower threshold.** If `t ≥ 0`, `α < β` and the output
is on at time `t`, then `α < u t`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem lt_of_isOn (ht : 0 ≤ t) (hαβ : α < β) (h : IsOn α β r₀ u t) : α < u t := by
  rcases h with ⟨t₁, ht₁, hβ, hα⟩ | ⟨-, hα⟩
  · rcases ht₁.2.lt_or_eq with hlt | rfl
    · exact hα t ⟨hlt, le_rfl⟩
    · exact hαβ.trans_le hβ
  · exact hα t ⟨ht, le_rfl⟩

/-- **The relay is off at the lower threshold.** If `t ≥ 0`, `α < β` and `u t ≤ α`, the output
is off at time `t`, whatever the initial state.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem not_isOn_of_le (ht : 0 ≤ t) (hαβ : α < β) (h : u t ≤ α) : ¬ IsOn α β r₀ u t :=
  fun hon => not_le.2 (lt_of_isOn ht hαβ hon) h

/-- **An off relay sees an input below the upper threshold.** If `t ≥ 0` and the output is off
at time `t`, then `u t < β`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem lt_of_not_isOn (ht : 0 ≤ t) (h : ¬ IsOn α β r₀ u t) : u t < β :=
  not_le.1 fun hβ => h (isOn_of_le ht hβ)

/-- **An on relay stays on above the lower threshold.** If the output is on at time `s`,
`s ≤ t` and `α < u τ` for every `τ ∈ (s, t]`, then the output is on at time `t`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem IsOn.of_forall_lt (hs : IsOn α β r₀ u s) (hst : s ≤ t)
    (h : ∀ τ ∈ Ioc s t, α < u τ) : IsOn α β r₀ u t := by
  rcases hs with ⟨t₁, ht₁, hβ, hα⟩ | ⟨hr, hα⟩
  · refine Or.inl ⟨t₁, ⟨ht₁.1, ht₁.2.trans hst⟩, hβ, fun τ hτ => ?_⟩
    rcases le_or_gt τ s with hτs | hτs
    · exact hα τ ⟨hτ.1, hτs⟩
    · exact h τ ⟨hτs, hτ.2⟩
  · refine Or.inr ⟨hr, fun τ hτ => ?_⟩
    rcases le_or_gt τ s with hτs | hτs
    · exact hα τ ⟨hτ.1, hτs⟩
    · exact h τ ⟨hτs, hτ.2⟩

/-- **An off relay stays off below the upper threshold.** If the output is off at time `s`,
`s ≤ t` and `u τ < β` for every `τ ∈ (s, t]`, then the output is off at time `t`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem not_isOn_of_forall_lt (hs : ¬ IsOn α β r₀ u s) (hst : s ≤ t)
    (h : ∀ τ ∈ Ioc s t, u τ < β) : ¬ IsOn α β r₀ u t := by
  rintro (⟨t₁, ht₁, hβ, hα⟩ | ⟨hr, hα⟩)
  · rcases le_or_gt t₁ s with h₁ | h₁
    · exact hs (Or.inl ⟨t₁, ⟨ht₁.1, h₁⟩, hβ, fun τ hτ => hα τ ⟨hτ.1, hτ.2.trans hst⟩⟩)
    · exact not_le.2 (h t₁ ⟨h₁, ht₁.2⟩) hβ
  · exact hs (Or.inr ⟨hr, fun τ hτ => hα τ ⟨hτ.1, hτ.2.trans hst⟩⟩)

/-- **A relay started on stays on above the lower threshold.** If `α < u τ` for every
`τ ∈ [0, t]`, the output of the relay with initial state on is on at time `t`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem isOn_true_of_forall_lt (h : ∀ τ ∈ Icc 0 t, α < u τ) : IsOn α β true u t :=
  Or.inr ⟨rfl, h⟩

/-- **A relay started off stays off below the upper threshold.** If `u τ < β` for every
`τ ∈ [0, t]`, the output of the relay with initial state off is off at time `t`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem not_isOn_false_of_forall_lt (h : ∀ τ ∈ Icc 0 t, u τ < β) : ¬ IsOn α β false u t := by
  rintro (⟨t₁, ht₁, hβ, -⟩ | ⟨hr, -⟩)
  · exact not_le.2 (h t₁ ht₁) hβ
  · exact Bool.false_ne_true hr

/-- **Initial output of a non-ideal relay.** At time `0` the output is on exactly when
`β ≤ u 0`, or the initial state is on and `α < u 0`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem isOn_zero_iff : IsOn α β r₀ u 0 ↔ β ≤ u 0 ∨ (r₀ = true ∧ α < u 0) := by
  constructor
  · rintro (⟨t₁, ht₁, hβ, -⟩ | ⟨hr, hα⟩)
    · obtain rfl : t₁ = 0 := le_antisymm ht₁.2 ht₁.1
      exact Or.inl hβ
    · exact Or.inr ⟨hr, hα 0 ⟨le_rfl, le_rfl⟩⟩
  · rintro (hβ | ⟨hr, hα⟩)
    · exact isOn_of_le le_rfl hβ
    · refine Or.inr ⟨hr, fun τ hτ => ?_⟩
      obtain rfl : τ = 0 := le_antisymm hτ.2 hτ.1
      exact hα

/-- **A non-ideal relay with constant input.** For a constant input `c` and `t ≥ 0`, the output
is on at time `t` exactly when `β ≤ c`, or the initial state is on and `α < c`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem isOn_const_iff {c : ℝ} (ht : 0 ≤ t) :
    IsOn α β r₀ (fun _ => c) t ↔ β ≤ c ∨ (r₀ = true ∧ α < c) := by
  constructor
  · rintro (⟨_, _, hβ, _⟩ | ⟨hr, hα⟩)
    · exact Or.inl hβ
    · exact Or.inr ⟨hr, hα 0 ⟨le_rfl, ht⟩⟩
  · rintro (hβ | ⟨hr, hα⟩)
    · exact isOn_of_le ht hβ
    · exact Or.inr ⟨hr, fun _ _ => hα⟩

/-- **When a non-ideal relay is off.** For thresholds `α < β`, a time `t` and an input
continuous on `[0, t]`, the output is off at time `t` exactly when either there is a time
`t₁ ∈ [0, t]` with `u t₁ ≤ α` such that `u τ < β` for all `τ ∈ (t₁, t]`, or the initial state is
off and `u τ < β` for all `τ ∈ [0, t]`. With initial state off, the two descriptions of the
output (on and off) are the two branches of the source's switching rule.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem not_isOn_iff (hαβ : α < β) (hu : ContinuousOn u (Icc 0 t)) :
    ¬ IsOn α β r₀ u t ↔ (∃ t₁ ∈ Icc 0 t, u t₁ ≤ α ∧ ∀ τ ∈ Ioc t₁ t, u τ < β) ∨
      (r₀ = false ∧ ∀ τ ∈ Icc 0 t, u τ < β) := by
  constructor
  · intro hoff
    set K : Set ℝ := Icc 0 t ∩ u ⁻¹' (Iic α ∪ Ici β) with hK
    have hKc : IsClosed K :=
      hu.preimage_isClosed_of_isClosed isClosed_Icc (isClosed_Iic.union isClosed_Ici)
    by_cases hne : K.Nonempty
    · have hbdd : BddAbove K := ⟨t, fun x hx => hx.1.2⟩
      have hmem := hKc.csSup_mem hne hbdd
      have hafter : ∀ τ ∈ Ioc (sSup K) t, α < u τ ∧ u τ < β := by
        intro τ hτ
        have hτK : τ ∉ K := fun h => not_le.2 hτ.1 (le_csSup hbdd h)
        have hτ0 : 0 ≤ τ := hmem.1.1.trans hτ.1.le
        exact ⟨not_le.1 fun h => hτK ⟨⟨hτ0, hτ.2⟩, Or.inl h⟩,
          not_le.1 fun h => hτK ⟨⟨hτ0, hτ.2⟩, Or.inr h⟩⟩
      have h2 : u (sSup K) ≤ α ∨ β ≤ u (sSup K) := hmem.2
      rcases h2 with hα | hβ
      · exact Or.inl ⟨sSup K, hmem.1, hα, fun τ hτ => (hafter τ hτ).2⟩
      · exact absurd (Or.inl ⟨sSup K, hmem.1, hβ, fun τ hτ => (hafter τ hτ).1⟩) hoff
    · have hall : ∀ τ ∈ Icc 0 t, α < u τ ∧ u τ < β := fun τ hτ =>
        ⟨not_le.1 fun h => hne ⟨τ, hτ, Or.inl h⟩, not_le.1 fun h => hne ⟨τ, hτ, Or.inr h⟩⟩
      cases r₀
      · exact Or.inr ⟨rfl, fun τ hτ => (hall τ hτ).2⟩
      · exact absurd (Or.inr ⟨rfl, fun τ hτ => (hall τ hτ).1⟩) hoff
  · rintro (⟨t₁, ht₁, hα, hβ⟩ | ⟨hr, hβ⟩)
    · exact not_isOn_of_forall_lt (not_isOn_of_le ht₁.1 hαβ hα) ht₁.2 hβ
    · subst hr
      exact not_isOn_false_of_forall_lt hβ

/-- **A non-ideal relay is continuous from the right.** For thresholds `α < β`, a time `t ≥ 0`
and an input continuous from the right at `t`, the output at every time close enough to the right
of `t` equals the output at `t`.

Source: Dmitrii Rachinskii and Samiha Rouf, *Dynamics of SIR model with heterogeneous
response to intervention policy*, arXiv:2103.07989 (2021), Section 2.2, switching rule (7). -/
theorem eventually_isOn_iff (hαβ : α < β) (ht : 0 ≤ t) (hu : ContinuousWithinAt u (Ici t) t) :
    ∀ᶠ s in 𝓝[≥] t, (IsOn α β r₀ u s ↔ IsOn α β r₀ u t) := by
  by_cases hon : IsOn α β r₀ u t
  · obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      (Filter.Tendsto.eventually_const_lt (lt_of_isOn ht hαβ hon) hu)
    filter_upwards [Ico_mem_nhdsGE hb] with s hs
    exact iff_of_true (hon.of_forall_lt hs.1 fun τ hτ => hsub ⟨hτ.1.le, hτ.2.trans_lt hs.2⟩) hon
  · obtain ⟨b, hb, hsub⟩ := mem_nhdsGE_iff_exists_Ico_subset.1
      (Filter.Tendsto.eventually_lt_const (lt_of_not_isOn ht hon) hu)
    filter_upwards [Ico_mem_nhdsGE hb] with s hs
    exact iff_of_false
      (not_isOn_of_forall_lt hon hs.1 fun τ hτ => hsub ⟨hτ.1.le, hτ.2.trans_lt hs.2⟩) hon

end MathlibExt.Analysis.Control.NonIdealRelay
