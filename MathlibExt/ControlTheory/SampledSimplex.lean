/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Safety of a sampled simplex architecture with latency

A plant evolves in continuous time under a primary or a backup controller. At sampled decision
times a monitor bounds, from a state estimate, the states that the primary controller can reach
over a lookahead horizon. It keeps the primary controller only if this bound lies in a set `R`,
contained in the safe set, that the backup controller keeps robustly invariant; otherwise it
switches to the backup controller, which takes effect within a nonnegative latency bound and
stays in effect. Suppose the lookahead horizon covers a decision period plus the latency bound,
and the primary controller is kept at the first decision time, or the backup controller is
already in effect there with the state in `R`. Then the state stays in the safe set from the
first decision time on.

The closed loops are represented by their trajectories: `primary a b y` and `backup a b y` say
that on the time interval `[a, b]`, `y` is a trajectory of the plant under the respective
controller and some admissible disturbance. The set `B` of times at which the backup controller
is in effect records the switching.

## References

* [K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron, *Run time assurance for
  safety-critical systems: an introduction to safety filtering approaches for complex control
  systems* (the section introducing the simplex architecture, pp. 27–28; latched implementations,
  pp. 20–21; the implicit simplex filter, pp. 34–35)][hobbs2022runtime]
-/

public section

open Filter Set

namespace ControlTheory

/-- **Safety of a sampled simplex architecture with latency.** Let `X` be a type of states with a
distance function `dist` (on `ℝⁿ` with a norm, `dist u v = ‖u - v‖`) and `x : ℝ → X` the state of
a plant that evolves in continuous time under a primary or a backup controller. For `a b : ℝ` and
`y : ℝ → X`, `primary a b y` (resp. `backup a b y`) means that on the time interval `[a, b]`, `y`
is a trajectory of the plant under the primary (resp. backup) controller and some admissible
disturbance; no property of these two predicates is assumed. The backup controller is in effect
at the times in `B : Set ℝ` and the primary controller at the other times. From the first
decision time `t 0` on, `x` follows the controller in effect: for `t 0 ≤ a ≤ b`, `primary a b x`
if no time in the open interval `(a, b)` is in `B`, and `backup a b x` if every time in `(a, b)`
is in `B` (so both hold when `a = b`). At the decision time `t k` the monitor has an estimate
`xhat k` and a set `Q k`, and it either keeps the primary controller (`keep k`) or decides a switch
to the backup controller (`¬ keep k`). Let `R ⊆ Safe` be sets of states, and assume:

1. robust backup invariance: if `y a ∈ R` and `backup a b y` for every `b ≥ a`, then `y s ∈ R`
   for every `s ≥ a`;
2. sound lookahead: `dist (x (t k)) (xhat k) ≤ ε` for every `k`, and `Q k` contains `y (t k + τ)`
   whenever `0 ≤ τ ≤ δ`, `primary (t k) (t k + τ) y` and `dist (y (t k)) (xhat k) ≤ ε`;
3. timing: `t` is strictly increasing with `t k → ∞` as `k → ∞`, `t (k + 1) - t k ≤ hmax` for
   every `k`, the latency bound `ℓmax` is nonnegative, a switch decided at `t k` takes effect
   within `ℓmax` (some time in `[t k, t k + ℓmax]` is in `B`), and `hmax + ℓmax ≤ δ`;
4. decision rule: `keep k` implies `Q k ⊆ R`, and switching is latched: if `a ∈ B` and
   `t 0 ≤ a`, then every time `s ≥ a` is in `B`.

Nothing else relates `keep` and `B`; in particular the backup controller may take effect without
a decided switch. If `keep 0`, or `t 0 ∈ B` and `x (t 0) ∈ R`, then `x s ∈ Safe` for every
`s ≥ t 0`.

Source: [K. L. Hobbs, M. L. Mote, M. C. L. Abate, S. D. Coogan and E. M. Feron, *Run time
assurance for safety-critical systems: an introduction to safety filtering approaches for complex
control systems* (the section introducing the simplex architecture, with its plant, primary
controller, backup controller, boundary monitor and decision logic, pp. 27–28; latched
implementations, pp. 20–21; the implicit simplex filter, which uses an overapproximation of the
reachable set and a robustly forward invariant backup set in the nondeterministic case,
pp. 34–35)][hobbs2022runtime]. The continuous-time composition with sampling and latency is
derived here. -/
theorem sampled_simplex_safety {X : Type*} [Dist X]
    (primary backup : ℝ → ℝ → (ℝ → X) → Prop) (x : ℝ → X) (B : Set ℝ) (t : ℕ → ℝ)
    (hprimary : ∀ a b, t 0 ≤ a → a ≤ b → Ioo a b ⊆ Bᶜ → primary a b x)
    (hbackup : ∀ a b, t 0 ≤ a → a ≤ b → Ioo a b ⊆ B → backup a b x)
    (Safe R : Set X) (hRS : R ⊆ Safe)
    (hinv : ∀ a (y : ℝ → X), (∀ b ≥ a, backup a b y) → y a ∈ R → ∀ s ≥ a, y s ∈ R)
    (xhat : ℕ → X) (Q : ℕ → Set X) (ε δ : ℝ) (hest : ∀ k, dist (x (t k)) (xhat k) ≤ ε)
    (hsound : ∀ k, ∀ τ ∈ Icc 0 δ, ∀ y : ℝ → X, primary (t k) (t k + τ) y →
      dist (y (t k)) (xhat k) ≤ ε → y (t k + τ) ∈ Q k)
    (ht : StrictMono t) (ht_top : Tendsto t atTop atTop) (hmax ℓmax : ℝ)
    (hgap : ∀ k, t (k + 1) - t k ≤ hmax) (keep : ℕ → Prop)
    (hlat : ∀ k, ¬ keep k → ∃ σ ∈ Icc (t k) (t k + ℓmax), σ ∈ B)
    (hℓ : 0 ≤ ℓmax) (hδ : hmax + ℓmax ≤ δ) (hkeep : ∀ k, keep k → Q k ⊆ R)
    (hlatch : ∀ a ∈ B, t 0 ≤ a → Ici a ⊆ B) (hinit : keep 0 ∨ (t 0 ∈ B ∧ x (t 0) ∈ R)) :
    ∀ s ≥ t 0, x s ∈ Safe := by
  classical
  -- Up to the first time the backup controller is in effect, the state is in `R`.
  have hpre : ∀ s, t 0 ≤ s → Ioo (t 0) s ⊆ Bᶜ → x s ∈ R := by
    intro s hs hB
    have hprim : ∀ j, t j ≤ s → primary (t j) s x := fun j hj ↦
      hprimary _ _ (ht.monotone (Nat.zero_le j)) hj
        ((Ioo_subset_Ioo_left (ht.monotone (Nat.zero_le j))).trans hB)
    -- A decision at `t j` that keeps the primary controller covers `s` if `s ≤ t j + δ`.
    have hQ : ∀ j, keep j → t j ≤ s → s - t j ≤ δ → x s ∈ R := by
      intro j hj hjs hsδ
      have e : t j + (s - t j) = s := by ring
      have h := hsound j (s - t j) ⟨sub_nonneg.mpr hjs, hsδ⟩ x (by rw [e]; exact hprim j hjs)
        (hest j)
      rw [e] at h
      exact hkeep j hj h
    -- `t K` is the last decision time at or before `s`.
    have hex : ∃ k, s < t (k + 1) := by
      obtain ⟨k, hk⟩ := (ht_top.eventually_gt_atTop s).exists
      exact ⟨k, hk.trans (ht (Nat.lt_succ_self k))⟩
    obtain ⟨K, hK, hKmin⟩ : ∃ K, s < t (K + 1) ∧ ∀ j < K, ¬ s < t (j + 1) :=
      ⟨Nat.find hex, Nat.find_spec hex, fun j hj ↦ Nat.find_min hex hj⟩
    have htK : t K ≤ s := by
      cases K with
      | zero => exact hs
      | succ j => exact not_lt.mp (hKmin j (Nat.lt_succ_self j))
    by_cases hall : ∀ j ≤ K, keep j
    · exact hQ K (hall K le_rfl) htK (by linarith [hgap K])
    · have hsw : ∃ j, j ≤ K ∧ ¬ keep j := by
        by_contra h
        exact hall fun j hj ↦ by
          by_contra hk
          exact h ⟨j, hj, hk⟩
      -- `t m` is the first decision time at which a switch is decided.
      obtain ⟨m, ⟨hmK, hm⟩, hmin⟩ : ∃ m, (m ≤ K ∧ ¬ keep m) ∧ ∀ j < m, ¬ (j ≤ K ∧ ¬ keep j) :=
        ⟨Nat.find hsw, Nat.find_spec hsw, fun j hj ↦ Nat.find_min hsw hj⟩
      obtain ⟨σ, ⟨hσ₁, hσ₂⟩, hσB⟩ := hlat m hm
      cases m with
      | zero =>
        obtain ⟨h0B, h0R⟩ := hinit.resolve_left hm
        rcases hs.eq_or_lt with h | h
        · rw [← h]
          exact h0R
        · exact absurd (hlatch _ h0B le_rfl (mem_Ici.mpr (by linarith)))
            (hB ⟨by linarith, by linarith⟩ : (t 0 + s) / 2 ∉ B)
      | succ j =>
        have hj : keep j := by
          by_contra hj
          exact hmin j (Nat.lt_succ_self j) ⟨by omega, hj⟩
        -- The switch decided at `t (j + 1)` takes effect at `σ ≥ s`.
        have hsσ : s ≤ σ := by
          by_contra hσs
          exact hB ⟨(ht (Nat.succ_pos j)).trans_le hσ₁, not_le.mp hσs⟩ hσB
        have hjK : t (j + 1) ≤ t K := ht.monotone hmK
        exact hQ j hj (by linarith [ht (Nat.lt_succ_self j)]) (by linarith [hgap j])
  intro s hs
  apply hRS
  by_cases hB : Ioo (t 0) s ⊆ Bᶜ
  · exact hpre s hs hB
  · -- Otherwise the backup controller is in effect from `a`, the infimum of its times.
    obtain ⟨b, hb, hbB⟩ := not_subset.mp hB
    have hbB' : b ∈ B := Classical.byContradiction fun h ↦ hbB h
    set S : Set ℝ := {u | u ∈ B ∧ t 0 ≤ u}
    have hSne : S.Nonempty := ⟨b, hbB', hb.1.le⟩
    have hSbdd : BddBelow S := ⟨t 0, fun u hu ↦ hu.2⟩
    have ha₀ : t 0 ≤ sInf S := le_csInf hSne fun u hu ↦ hu.2
    have has : sInf S ≤ s := (csInf_le hSbdd ⟨hbB', hb.1.le⟩).trans hb.2.le
    have hpre_a : Ioo (t 0) (sInf S) ⊆ Bᶜ := fun u hu huB ↦
      not_lt.mpr (csInf_le hSbdd ⟨huB, hu.1.le⟩) hu.2
    have hback : ∀ b' ≥ sInf S, backup (sInf S) b' x := fun b' hb' ↦
      hbackup _ _ ha₀ hb' fun u hu ↦ by
        obtain ⟨v, hv, hvu⟩ := exists_lt_of_csInf_lt hSne hu.1
        exact hlatch v hv.1 hv.2 (mem_Ici.mpr hvu.le)
    exact hinv _ x hback (hpre _ ha₀ hpre_a) s has

end ControlTheory
