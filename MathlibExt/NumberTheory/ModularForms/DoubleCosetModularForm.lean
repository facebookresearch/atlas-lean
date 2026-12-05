/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.DoubleCosetOperator

/-!
# The double coset operator `[Γ α Γ]_k` on modular forms

For an arithmetic subgroup `Γ` of `GL₂(ℝ)`, `k : ℤ` and `α ∈ GL₂(ℚ)`:

* `ModularForm.doubleCosetMap Γ α`: `f ↦ f ∣ [Γ α Γ]_k`, Mathlib's trace of the translate
  `f ∣[k] α`, for modular forms;
* `ModularForm.coe_doubleCosetMap_eq_sum`: it is `∑_{a ∈ t} f ∣[k] a` for any finite set `t` with
  `Γ α Γ` the disjoint union of the right cosets `Γ a`.

These are the modular-form counterparts of `CuspForm.doubleCosetMap` and
`CuspForm.coe_doubleCosetMap_eq_sum`; both sums come from
`ModularForm.sum_quotientFunc_translate_eq_sum`.
-/

@[expose] public section

open Matrix ConjAct Pointwise

namespace ModularForm

variable {k : ℤ}

-- The double coset operator `f ↦ f ∣ [Γ α Γ]_k` on modular forms: Mathlib's trace from
-- `α⁻¹ Γ α` to `Γ` of the translate `f ∣[k] α`.
noncomputable def doubleCosetMap (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) (f : ModularForm Γ k) : ModularForm Γ k :=
  haveI : (toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ).IsFiniteRelIndex Γ :=
    ⟨by
      rw [← Subgroup.inf_relIndex_right, inf_comm]
      exact Subgroup.IsArithmetic.relIndex_inf_conj_ne_zero Γ α⟩
  ModularForm.trace Γ (ModularForm.translate f (GeneralLinearGroup.map (Rat.castHom ℝ) α))

/-- **The double coset operator on modular forms as a sum over right cosets.** Let $\Gamma$ be an
arithmetic subgroup of $\mathrm{GL}_2(\mathbb{R})$, $\alpha \in \mathrm{GL}_2(\mathbb{Q})$, and
$t$ a finite set with $\Gamma \alpha \Gamma = \bigcup_{a \in t} \Gamma a$, the right cosets
$\Gamma a$, $a \in t$, being pairwise disjoint. Then for every modular form $f$ of weight $k$ for
$\Gamma$, the modular form `doubleCosetMap Γ α f` (the trace from $\alpha^{-1} \Gamma \alpha$ to
$\Gamma$ of $f \mid_k \alpha$) is
$$f \mid [\Gamma \alpha \Gamma]_k = \sum_{a \in t} f \mid_k a,$$
with $\mid_k$ Mathlib's weight-$k$ slash action. In particular it does not depend on the
representatives.

Source: J. S. Milne, *Modular Functions and Modular Forms*, course notes, version 1.31 (2017),
<https://www.jmilne.org/math/CourseNotes/MF.pdf>, Chapter I, §5, Lemma 5.30 and its proof, p. 80,
and p. 83, the action (9) on modular forms; the proof is the one of
`CuspForm.coe_doubleCosetMap_eq_sum`, through `ModularForm.sum_quotientFunc_translate_eq_sum`. -/
theorem coe_doubleCosetMap_eq_sum (Γ : Subgroup (GL (Fin 2) ℝ)) [Γ.IsArithmetic]
    (α : GL (Fin 2) ℚ) (f : ModularForm Γ k) {t : Finset (GL (Fin 2) ℝ)}
    (ht : (Γ : Set (GL (Fin 2) ℝ)) * {GeneralLinearGroup.map (Rat.castHom ℝ) α} *
        (Γ : Set (GL (Fin 2) ℝ)) = ⋃ a ∈ t, (Γ : Set (GL (Fin 2) ℝ)) * {a})
    (hdisj : ∀ a ∈ t, ∀ a' ∈ t,
      (((Γ : Set (GL (Fin 2) ℝ)) * {a}) ∩ ((Γ : Set (GL (Fin 2) ℝ)) * {a'})).Nonempty → a = a') :
    ⇑(doubleCosetMap Γ α f) = ∑ a ∈ t, ⇑f ∣[k] a := by
  have : (toConjAct (GeneralLinearGroup.map (Rat.castHom ℝ) α)⁻¹ • Γ).IsFiniteRelIndex Γ :=
    ⟨by
      rw [← Subgroup.inf_relIndex_right, inf_comm]
      exact Subgroup.IsArithmetic.relIndex_inf_conj_ne_zero Γ α⟩
  rw [doubleCosetMap, ModularForm.coe_trace]
  exact sum_quotientFunc_translate_eq_sum Γ α _ (ModularForm.coe_translate f _)
    (fun δ hδ => SlashInvariantFormClass.slash_action_eq f δ hδ) ht hdisj

end ModularForm
