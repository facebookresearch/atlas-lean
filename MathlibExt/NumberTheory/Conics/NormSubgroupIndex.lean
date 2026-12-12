/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.GroupTheory.Index
import MathlibExt.NumberTheory.Padics.HilbertSymbol.Bilinear
import MathlibExt.NumberTheory.Padics.HilbertSymbol.NormCriterion

/-!
# Compute the index of the local quadratic norm subgroup

## References

* J. Voight, [*Quaternion algebras*](https://quatalg.org/), author edition v1.0.7u, §12.4, Lemma 12.4.6, pp. 188–189; K. Conrad, [*Quaternion algebras*](https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf), §4, Theorems 4.14 and 4.21, pp. 12–13.
-/

namespace Padic

open HilbertSymbol

variable {p : ℕ} [Fact p.Prime]

private theorem norm_iff (a b : ℚ_[p]ˣ) : (∃ x y : ℚ_[p], (a : ℚ_[p]) = x^2 - b*y^2) ↔
    padicHilbertSymbol p a b = 1 :=
  (hilbertSymbol.eq_one_iff_exists_eq_sq_sub_mul_sq two_ne_zero a b).symm

/-- **The quadratic norm subgroup.** Its elements are the nonzero $p$-adic numbers
of the form $x^2-by^2$, for a fixed nonzero $b$.

Source: K. Conrad, [*Quaternion algebras*](https://kconrad.math.uconn.edu/blurbs/ringtheory/quaternionalg.pdf),
§4, Definition 4.13 and Theorem 4.14, p. 12. -/
@[expose] public def quadraticNormSubgroup (b : ℚ_[p]ˣ) : Subgroup ℚ_[p]ˣ where
  carrier := {a | ∃ x y : ℚ_[p], (a : ℚ_[p]) = x^2 - b*y^2}
  one_mem' := ⟨1,0,by simp⟩
  mul_mem' := by
    intro a c ha hc; apply (norm_iff _ b).mpr
    rw [padicHilbertSymbol.mul_left, (norm_iff a b).mp ha, (norm_iff c b).mp hc, one_mul]
  inv_mem' := by
    intro a ha; apply (norm_iff _ b).mpr
    have h := padicHilbertSymbol.mul_left a⁻¹ a b
    rw [inv_mul_cancel, (norm_iff a b).mp ha, mul_one] at h
    exact h.symm.trans ((norm_iff 1 b).mp ⟨1,0,by simp⟩)

/-- **Local quadratic norm index.** Let $p$ be a prime and $b$ a nonzero element of
$\mathbb{Q}_p$. The nonzero values of $x^2-by^2$ for $x,y\in\mathbb{Q}_p$ form a subgroup of
$\mathbb{Q}_p^\times$ of index two if $b$ is nonsquare and index one if $b$ is square. This
includes $p=2$.

Source: J. Voight, [*Quaternion algebras*](https://quatalg.org/), v1.0.7u, §12.4,
Lemma 12.4.6, pp. 188–189. The index is computed here using the kernel of the Hilbert character. -/
public theorem quadraticNormSubgroup_index (b : ℚ_[p]ˣ) [Decidable (IsSquare b)] :
    (quadraticNormSubgroup b).index = if IsSquare b then 1 else 2 := by
  have hm (a : ℚ_[p]ˣ) : a ∈ quadraticNormSubgroup b ↔ padicHilbertSymbol p a b = 1 := norm_iff _ _
  by_cases hb : IsSquare b
  · have H := (padicHilbertSymbol.forall_eq_one_iff_isSquare b).mpr hb
    have ht : quadraticNormSubgroup b = ⊤ :=
      top_unique (fun a _ ↦ (hm a).mpr (H a))
    rw [ite_eq_left hb, ht, Subgroup.index_top]
  · have H := (padicHilbertSymbol.forall_eq_one_iff_isSquare b).not.mpr hb
    push Not at H
    obtain ⟨t,ht⟩ := H
    rw [ite_eq_right hb, Subgroup.index_eq_two_iff_exists_notMem_and]
    refine ⟨t,(hm t).not.mpr ht,fun a ↦ ?_⟩
    rcases padicHilbertSymbol.eq_one_or_neg_one a b with ha | ha
    · exact Or.inr ((hm a).mpr ha)
    · apply Or.inl; apply (hm _).mpr
      rw [padicHilbertSymbol.mul_left, ha,
        (padicHilbertSymbol.eq_one_or_neg_one t b).resolve_left ht]
      decide

end Padic
