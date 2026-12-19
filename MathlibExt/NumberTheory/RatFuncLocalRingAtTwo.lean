/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.Curve.RationalWeilReciprocity
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
import Mathlib.Tactic

/-!
# The rational local ring at the point two

Use the embedded localization inside the rational function field, not the totalized value
at a pole. Coprimality of the reduced numerator and denominator detects which side of the
valuation ring a fraction lies on. On this ring the ratio of polynomial evaluations computes
the actual residue.
-/

namespace MathlibExt.NumberTheory
open AlgebraicCurve AlgebraicCurve.RationalFunctionField Polynomial
open scoped Polynomial
noncomputable section
variable (k : Type*) [Field k]

/-- **Reduced denominators, normalized orders and residues at two.** The local ring is the
valuation subring of the linear prime in $k(X)$. At a regular fraction evaluation there
agrees with its residue, and vanishing detects the maximal ideal. The order formula uses
only nonzero fractions, not a convention for the order of zero.

Source: Andrew V. Sutherland, MIT 18.785 *Number Theory I*, Fall 2021, Lecture 2, Example 2.4,
p. 2, <https://math.mit.edu/classes/18.785/2021fa/LectureNotes2.pdf>. -/
public theorem ratfunc_local_ring_at_two_residue_and_order :
    let a := (2 : k); let v := placeOfPoint k a
    (∀ x : RatFunc k, x ∈ v.toValuationSubring ↔ x.denom.eval a ≠ 0) ∧
    (∀ x : RatFunc k, x ≠ 0 → v.ord x =
      (x.num.rootMultiplicity a : ℤ) - x.denom.rootMultiplicity a) ∧
    ∀ x : v.toValuationSubring,
      (v.residueEquiv (isRational_placeOfPoint a)).symm (IsLocalRing.residue _ x) =
          RatFunc.eval (RingHom.id k) a (x : RatFunc k) ∧
        (x ∈ IsLocalRing.maximalIdeal _ ↔ RatFunc.eval (RingHom.id k) a (x : RatFunc k) = 0) := by
  classical
  intro a v
  have nz (q : k[X]) (hq : q ≠ 0) : algebraMap k[X] (RatFunc k) q ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective k[X] (RatFunc k))).mpr hq
  have ord (x : RatFunc k) (hx : x ≠ 0) : v.ord x =
      (x.num.rootMultiplicity a : ℤ) - x.denom.rootMultiplicity a := by
    have eq := x.num_div_denom; rw [div_eq_mul_inv] at eq
    calc
      _ = v.ord (algebraMap k[X] (RatFunc k) x.num * (algebraMap k[X] (RatFunc k) x.denom)⁻¹) :=
        congrArg _ eq.symm
      _ = _ := by
        rw [v.ord_mul (nz _ (RatFunc.num_ne_zero hx)) (inv_ne_zero (nz _ x.denom_ne_zero)),
          v.ord_inv,ord_placeOfPoint_algebraMap a (RatFunc.num_ne_zero hx),
          ord_placeOfPoint_algebraMap a x.denom_ne_zero]; rfl
  have mem (x : RatFunc k) : x ∈ v.toValuationSubring ↔ x.denom.eval a ≠ 0 := by
    rcases eq_or_ne x 0 with rfl|hx
    · simp
    rw [v.mem_iff_ord_nonneg hx,ord x hx]; by_cases hd : x.denom.eval a = 0
    · have hn : x.num.eval a ≠ 0 := by
        intro hn; obtain ⟨u,w,h⟩ := x.isCoprime_num_denom
        have H := congrArg (Polynomial.eval a) h; simp [hd,hn] at H
      have h0 := Polynomial.rootMultiplicity_eq_zero hn
      have hpos := (Polynomial.rootMultiplicity_pos x.denom_ne_zero).mpr hd
      simp only [h0, Nat.cast_zero, ne_eq,hd,not_true_eq_false,iff_false]; omega
    · simp [Polynomial.rootMultiplicity_eq_zero hd,hd]
  refine ⟨mem,ord,?_⟩
  intro x; let z := (x : RatFunc k); let h := isRational_placeOfPoint a
  have hd := (mem z).mp x.property
  have embed (q : k[X]) : algebraMap k[X] (RatFunc k) q ∈ v.toValuationSubring :=
    algebraMap_mem_ofHeightOneSpectrum k _ q
  have eq : v.evalAt h z * z.denom.eval a = z.num.eval a := by
    rw [← evalAt_placeOfPoint_algebraMap a z.denom,← evalAt_placeOfPoint_algebraMap a z.num,
      ← v.evalAt_mul h x.property (embed _)]
    exact congrArg _ ((div_eq_iff (nz _ z.denom_ne_zero)).mp z.num_div_denom).symm
  have res : (v.residueEquiv h).symm (IsLocalRing.residue _ x) =
      RatFunc.eval (RingHom.id k) a z := by
    change v.residueInv h (IsLocalRing.residue _ x) = _
    rw [← v.evalAt_of_mem h x.property]; simpa [RatFunc.eval] using (eq_div_iff hd).mpr eq
  refine ⟨res,?_⟩; rw [← res,EmbeddingLike.map_eq_zero_iff,IsLocalRing.residue_eq_zero_iff]

end
end MathlibExt.NumberTheory
