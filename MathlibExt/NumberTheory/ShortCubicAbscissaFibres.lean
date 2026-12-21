/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.FieldTheory.RatFunc.Degree
public import Mathlib.FieldTheory.KummerPolynomial
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.Tactic

/-!
# The degree of the abscissa projection on a short plane cubic

## References

* J. S. Milne, *Elliptic Curves*, second edition, I, Example 4.25.
-/

open Polynomial Module
open scoped IntermediateField
namespace IntermediateField

open Classical in
/-- **The abscissa map of a short cubic has degree two in every characteristic.**
For $a,b$ in a field $k$, let $y$ satisfy $y^2=x^3+ax+b$ over the rational function field $k(x)$;
then $y$ generates a quadratic extension of $k(x)$. Away from characteristic two it is separable,
with two geometric points above every nonroot and one above a root. In characteristic two the
extension is purely inseparable and every geometric point fiber is a singleton. No smoothness
assumption is made on the characteristic-two plane model.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), I, Example 4.25, p. 39. -/
public theorem short_cubic_abscissa_degree_and_geometric_fibres {k : Type*} [Field k]
    (a b : k) (y : AlgebraicClosure (RatFunc k)) :
    let R := RatFunc k; let f : k[X] := X^3+C a*X+C b; let g := algebraMap k[X] R f
    y^2=algebraMap R _ g →
      let E := R⟮y⟯; let geom := fun u : AlgebraicClosure k => aeval u f
      finrank R E=2 ∧ (ringChar k ≠ 2 → Algebra.IsSeparable R E ∧
        ∀ u : AlgebraicClosure k, Nat.card {v : AlgebraicClosure k // v^2=geom u}=
          if geom u=0 then 1 else 2) ∧
      (ringChar k=2 → IsPurelyInseparable R E ∧
        ∀ u : AlgebraicClosure k, ∃! v : AlgebraicClosure k, v^2=geom u) := by
  classical
  intro R f g root E geom
  have deg : f.natDegree=3 := by dsimp [f]; compute_degree!
  have gn : g≠0 := RatFunc.algebraMap_ne_zero (ne_zero_of_natDegree_gt (by omega : 0<f.natDegree))
  have ir : Irreducible (X^2-C g) := irreducible_X_pow_sub_C_of_prime Nat.prime_two (by
    intro v e; have vn : v≠0 := by rintro rfl; simp [gn.symm] at e
    have h := congrArg RatFunc.intDegree e
    change (v^2).intDegree=(algebraMap k[X] (RatFunc k) f).intDegree at h
    rw [pow_two,RatFunc.intDegree_mul vn vn,RatFunc.intDegree_polynomial,deg] at h
    norm_num at h; omega)
  let F : R[X] := X^2-C g; have mon : F.Monic := monic_X_pow_sub_C _ (by decide)
  have hF : aeval y F=0 := by simp [F,root]
  have m := (minpoly.eq_of_irreducible_of_monic ir hF mon).symm
  refine ⟨?_,?_,?_⟩
  · rw [adjoin.finrank (show IsIntegral R y from ⟨F,mon,hF⟩),m,natDegree_X_pow_sub_C]
  · intro h2
    have tw : (2:k)≠0 := by
      intro h; exact h2 (CharP.ringChar_of_prime_eq_zero Nat.prime_two
        (show ((2:ℕ):k)=0 by simpa using h))
    let : NeZero (2:R) := ⟨by
      simpa only [map_ofNat] using (map_ne_zero (RatFunc.C : k →+* RatFunc k)).mpr tw⟩
    have sep : Algebra.IsSeparable R E := by
      apply (isSeparable_adjoin_simple_iff_isSeparable R (AlgebraicClosure R)).mpr
      change (minpoly R y).Separable
      rw [m]; exact separable_X_pow_sub_C g (by simpa using NeZero.ne (2:R)) gn
    refine ⟨sep,?_⟩; intro u
    obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (geom u) (by decide : 0<2)
    have tw' : (2:AlgebraicClosure k)≠0 := by
      simpa only [map_ofNat] using (map_ne_zero (algebraMap k (AlgebraicClosure k))).mpr tw
    have A : {v : AlgebraicClosure k | v^2=geom u} = {s,-s} := by
      ext v; rw [←hs]; simp only [Set.mem_ofPred_eq,Set.mem_insert_iff,
        Set.mem_singleton_iff,sq_eq_sq_iff_eq_or_eq_neg]
    change Nat.card ↥{v : AlgebraicClosure k | v^2=geom u}= _
    rw [Nat.card_coe_set_eq,A]; by_cases z : geom u=0
    · have sn : s=0 := by simpa [z] using hs
      simp [sn,z]
    · have ne : s≠ -s := by
        intro e; have t : (2:AlgebraicClosure k)*s=0 := by linear_combination e
        have sz := (mul_eq_zero.mp t).resolve_left tw'; exact z (by simp [←hs,sz])
      simp [z,ne]
  · intro h2; let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    let : CharP k 2 := h2 ▸ ringChar.charP k
    let : CharP R 2 := inferInstanceAs (CharP (RatFunc k) 2)
    refine ⟨(isPurelyInseparable_adjoin_simple_iff_pow_mem R (AlgebraicClosure R) 2).mpr
      ⟨1,g,by simpa using root.symm⟩,?_⟩
    intro u; obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (geom u) (by decide : 0<2)
    refine ⟨s,hs,?_⟩; intro v hv
    exact (frobenius_inj (AlgebraicClosure k) 2) (hv.trans hs.symm)

end IntermediateField
