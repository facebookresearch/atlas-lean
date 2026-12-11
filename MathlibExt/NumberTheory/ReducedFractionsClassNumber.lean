/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# Reduced fractions and class number one

A pair of coprime algebraic integers completes to a determinant-one matrix. Conversely,
reducing the slope of two generators of an ideal produces a single generator of the ideal.

## References

* K. Conrad, *Ideal classes and SL₂*, Theorem 2.1 and the discussion on p. 2,
  <https://kconrad.math.uconn.edu/blurbs/gradnumthy/SL2classno.pdf>.
-/

namespace NumberField

/-- **Reduced fractions characterize class number one.**
Let $K$ be a number field with ring of integers $O$. Its class number is one if and only
if every $x\in K$ can be written $a/b$ with $b\ne0$ and $a,b\in O$ generating the unit
ideal. Equivalently, every such slope is the ratio of the entries in the first column
of some matrix in $\mathrm{SL}_2(O)$ with nonzero lower-left entry.

Source: K. Conrad, *Ideal classes and SL₂*, Theorem 2.1 and surrounding discussion, p. 2,
<https://kconrad.math.uconn.edu/blurbs/gradnumthy/SL2classno.pdf>. -/
public theorem classNumber_one_iff_reduced_fractions (K : Type*) [Field K] [NumberField K] :
    let reduced := ∀ x : K, ∃ a b : 𝓞 K, b ≠ 0 ∧ IsCoprime a b ∧ (a : K)/b = x
    (classNumber K = 1 ↔ reduced) ∧ (reduced ↔ ∀ x : K,
      ∃ M : Matrix.SpecialLinearGroup (Fin 2) (𝓞 K), M 1 0 ≠ 0 ∧
        (M 0 0 : K) / M 1 0 = x) := by
  intro reduced; constructor
  · rw [classNumber_eq_one_iff]; constructor
    · intro h x
      exact ⟨IsFractionRing.num (𝓞 K) x, IsFractionRing.den (𝓞 K) x,
        nonZeroDivisors.coe_ne_zero _, (IsFractionRing.num_den_reduced _ _).isCoprime,
        IsFractionRing.mk'_num_den' _ _⟩
    · intro H; constructor; intro I
      by_cases hz : I = ⊥
      · subst I; infer_instance
      obtain ⟨b,hb,hb0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hz
      obtain ⟨a,ha⟩ := IsDedekindDomain.exists_eq_span_pair hb hb0
      have hai : a ∈ I := ha ▸ Ideal.subset_span (by simp)
      obtain ⟨u,v,hv,⟨s,t,hst⟩,hdiv⟩ := H ((a:K)/b)
      have h : u*b = a*v := by
        apply Subtype.ext
        change (u : K) * (b : K) = (a : K) * (v : K)
        exact (div_eq_div_iff (by exact_mod_cast hv) (by exact_mod_cast hb0)).mp hdiv
      let g := s*a+t*b
      have hga : g*u = a := by dsimp [g]; linear_combination a*hst+t*h
      have hgb : g*v = b := by dsimp [g]; linear_combination b*hst-s*h
      refine ⟨g,le_antisymm ?_ ?_⟩
      · rw [ha,Ideal.span_le]; rintro z (rfl | rfl) <;> apply Ideal.mem_span_singleton.mpr
        · exact ⟨v,hgb.symm⟩
        · exact ⟨u,hga.symm⟩
      · exact (I.span_singleton_le_iff_mem).mpr
          (I.add_mem (I.mul_mem_left _ hai) (I.mul_mem_left _ hb))
  · constructor
    · intro H x; obtain ⟨a,b,hb,⟨u,v,h⟩,hx⟩ := H x
      exact ⟨⟨!![a,-v;b,u],by simpa [Matrix.det_fin_two,mul_comm] using h⟩,hb,hx⟩
    · intro H x; obtain ⟨M,hb,hx⟩ := H x
      refine ⟨M 0 0,M 1 0,hb,⟨M 1 1,-M 0 1,?_⟩,hx⟩
      have hd := M.property; rw [Matrix.det_fin_two] at hd
      simpa only [sub_eq_add_neg, neg_mul, mul_comm] using hd

end NumberField
