/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeStabilizer
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
import Mathlib.Tactic

/-!
# The order-three rotation of an equianharmonic cubic

## References

* J. S. Milne, *Elliptic Curves*, second edition, III, Example 3.18(b).
-/

namespace WeierstrassCurve.Affine
open WeierstrassCurve

/-- **The equianharmonic rotation of a complex cubic fixes exactly three points.**
On the complex curve $y^2=x^3+b$ with $b\ne0$, multiplication of the abscissa by a primitive
cube root of unity $\rho$ acts on the group of complex points as an additive automorphism of
exact order three. Its fixed subgroup is cyclic of order three,
consisting of infinity and the points $(0,\pm s)$ for $s^2=b$.

Source: J. S. Milne, [*Elliptic Curves*, second edition](https://www.jmilne.org/math/Books/EC2.pdf), III, Example 3.18(b), p. 100. The rotation and its order are stated there; its fixed subgroup and its generators are derived here. -/
public theorem equianharmonic_cubic_rotation_fixed_subgroup (b s ρ : ℂ) (hb : b ≠ 0)
    (hs : s ^ 2 = b) (hρ : IsPrimitiveRoot ρ 3) :
    let E : Affine ℂ := ⟨0,0,0,0,b⟩
    ∃ A : E.Point ≃+ E.Point, orderOf (A.toEquiv : Equiv.Perm E.Point)=3 ∧
      (∀ x y : ℂ, ∀ h : E.Nonsingular x y, ∃ h' : E.Nonsingular (ρ*x) y,
        A (.some x y h)=.some (ρ*x) y h') ∧
      ∃ h₁ : E.Nonsingular 0 s, ∃ h₂ : E.Nonsingular 0 (-s),
        let H := (A.toAddMonoidHom-AddMonoidHom.id E.Point).ker
        H.carrier=({0,.some 0 s h₁,.some 0 (-s) h₂} : Set E.Point) ∧
          Nat.card H=3 ∧ IsAddCyclic H := by
  classical
  intro E; have q := hρ.pow_eq_one; have nz := hρ.ne_zero (by decide : 3≠0)
  have sn : s≠0 := by rintro rfl; simp_all
  let u := Units.mk0 (ρ^2) (pow_ne_zero _ nz)
  let V : VariableChange ℂ := ⟨u,0,0,0⟩
  have uu : (u:ℂ)^2=ρ := by change (ρ^2)^2=ρ; linear_combination ρ*q
  have uc : (u:ℂ)^3=1 := by change (ρ^2)^3=1; rw [pow_right_comm,q,one_pow]
  have C : V • E=E := by
    have six : (↑u ^ 6:ℂ)⁻¹*b=b := by
      rw [show (u:ℂ)^6=((u:ℂ)^3)^2 by ring,uc]; simp
    ext <;> simp [variableChange_def,V,E,six]
  let A := stabilizerAddEquiv E ⟨V,MulAction.mem_stabilizer_iff.mpr C⟩
  have behaviour (x y : ℂ) (h : E.Nonsingular x y) : ∃ h' : E.Nonsingular (ρ*x) y,
      A (.some x y h)=.some (ρ*x) y h' := by
    have H := stabilizerAddEquiv_some E ⟨V,MulAction.mem_stabilizer_iff.mpr C⟩ h
    dsimp only [V] at H; simp only [uu,uc,one_mul,add_zero,mul_zero,zero_mul] at H
    exact ⟨_,H⟩
  let : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have ord : orderOf (A.toEquiv : Equiv.Perm E.Point)=3 := by
    apply orderOf_eq_prime (p := 3)
    · ext P; rcases P with _|⟨x,y,h⟩
      · change A (A (A 0))=0; simp
      · obtain ⟨h₁,e₁⟩ := behaviour x y h
        obtain ⟨h₂,e₂⟩ := behaviour _ _ h₁; obtain ⟨h₃,e₃⟩ := behaviour _ _ h₂
        change A (A (A (.some x y h)))=_; rw [e₁,e₂,e₃]
        change Point.some _ y h₃=Point.some x y h
        rw [Point.some.injEq]; exact ⟨by linear_combination x*q,rfl⟩
    · obtain ⟨v,hv⟩ := IsAlgClosed.exists_pow_nat_eq (1+b) (by decide : 0<2)
      have h : E.Nonsingular 1 v := by rw [nonsingular_iff,equation_iff]; simp [E,hv]
      obtain ⟨h',e⟩ := behaviour 1 v h; intro H
      have id : A (.some 1 v h)=.some 1 v h := DFunLike.congr_fun H (.some 1 v h)
      have same := (Point.some.inj (id.symm.trans e)).1
      exact hρ.ne_one (by decide) (by simpa using same.symm)
  refine ⟨A,ord,behaviour,?_⟩
  have mk (v : ℂ) (sq : v^2=b) : E.Nonsingular 0 v := by
    have non : v≠ -v := by
      intro e; apply hb; have z : v=0 := by linear_combination e/2
      rw [←sq,z]; norm_num
    simpa [nonsingular_iff,equation_iff,E,sq] using non
  let h₁ := mk s hs; let h₂ := mk (-s) (by simpa using hs)
  refine ⟨h₁,h₂,?_⟩; let H := (A.toAddMonoidHom-AddMonoidHom.id E.Point).ker
  have setEq : (H:Set E.Point)={0,.some 0 s h₁,.some 0 (-s) h₂} := by
    ext P; change A P-P=0 ↔ _; rw [sub_eq_zero]
    rcases P with _|⟨x,y,h⟩
    · simp [←Point.zero_def]
    · obtain ⟨h',e⟩ := behaviour x y h; rw [e]; simp only [Point.some.injEq,and_true,
        Set.mem_insert_iff,Set.mem_singleton_iff,Point.some_ne_zero,false_or]
      constructor
      · intro e; have x0 : x=0 := by
          apply (mul_eq_zero.mp (show (ρ-1)*x=0 by linear_combination e)).resolve_left
            (sub_ne_zero.mpr (hρ.ne_one (by decide)))
        have ysq := (equation_iff ..).mp h.1; rw [x0] at ysq; simp [E] at ysq
        have y2 : y=s ∨ y= -s := sq_eq_sq_iff_eq_or_eq_neg.mp (ysq.trans hs.symm)
        rcases y2 with rfl|rfl <;> simp [x0]
      · rintro (⟨rfl,_⟩|⟨rfl,_⟩) <;> ring
  have card : Nat.card H=3 := by
    let S : Finset E.Point := {0,.some 0 s h₁,.some 0 (-s) h₂}
    have ec : (H:Set E.Point)=S := by simpa [S] using setEq
    calc
      _ = Nat.card ↥(S:Set E.Point) := by change Nat.card ↥(H:Set E.Point)=_; rw [ec]
      _ = S.card := by simp
      _ = 3 := by
        have sneg : s≠ -s := by intro e; apply sn; linear_combination e/2
        simp [S,Finset.card_insert_of_notMem,Point.some.injEq,sneg]
  let : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact ⟨setEq,card,isAddCyclic_of_prime_card card⟩

end WeierstrassCurve.Affine
