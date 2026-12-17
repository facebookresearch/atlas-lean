/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.Algebra.CubicDiscriminant
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Algebra.Polynomial.Eval.Irreducible
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Tactic

/-!
# Distinguishing two rational cubic fields at seventeen

## References

* J. S. Milne, *Algebraic Number Theory*, v3.08, Examples 3.48–3.49.
-/

namespace Polynomial

private lemma cubic_irred (u v : ℤ) (p : ℕ) [Fact p.Prime]
    (h : ∀ t : ZMod p, t^3+u*t+v≠0) : Irreducible (X^3+C (u:ℚ)*X+C (v:ℚ)) := by
  let f : ℤ[X] := X^3+C u*X+C v
  have mon : f.Monic := by dsimp [f]; monicity!
  have red : Irreducible (f.map (Int.castRingHom (ZMod p))) := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · have d : (f.map (Int.castRingHom (ZMod p))).natDegree=3 := by
        rw [mon.natDegree_map]; dsimp [f]; compute_degree!
      rw [d]; decide
    · intro t ht; exact h t (by simpa [IsRoot.def,f,eval_map] using ht)
  simpa [f] using (IsPrimitive.Int.irreducible_iff_irreducible_map_cast mon.isPrimitive).mp
    (mon.irreducible_of_irreducible_map _ _ red)

/-- **Two cubic stem fields of discriminant minus 4027 distinguished at seventeen.**
Let $f=X^3+10X+1$ and $g=X^3-8X+15$. Both rational cubics are irreducible and both have
polynomial discriminant $-4027$. Modulo $17$, the first has no root, whereas the second
factors as $(X+4)(X+6)(X+7)$. The rational stem fields are not isomorphic.

Source: J. S. Milne, [*Algebraic Number Theory*](https://www.jmilne.org/math/CourseNotes/ANT.pdf), version 3.08, Examples 3.48–3.49, pp. 64–65. The proof using embeddings in the seventeen-adic field is derived here. -/
public theorem discriminant_minus_4027_cubics_not_isomorphic :
    let f : ℚ[X] := X^3+10*X+1; let g : ℚ[X] := X^3-8*X+15
    Irreducible f ∧ Irreducible g ∧ (⟨1,0,10,1⟩ : Cubic ℚ).discr = -4027 ∧
      (⟨1,0,-8,15⟩ : Cubic ℚ).discr = -4027 ∧
      (∀ t : ZMod 17, t^3+10*t+1≠0) ∧
      (X^3-8*X+15 : (ZMod 17)[X])=(X+4)*(X+6)*(X+7) ∧
      IsEmpty (AdjoinRoot f ≃ₐ[ℚ] AdjoinRoot g) := by
  intro f g
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  have f17 : ∀ t : ZMod 17, t^3+10*t+1≠0 := by decide
  have r1 := cubic_irred 10 1 17 (by simpa using f17)
  have r2 := cubic_irred (-8) 15 13 (by decide)
  refine ⟨by simpa [f,map_ofNat] using r1,by simpa [g,sub_eq_add_neg,map_ofNat] using r2,
    by norm_num [Cubic.discr],
    by norm_num [Cubic.discr],f17,?_,?_⟩
  · have h : (17 : (ZMod 17)[X])=0 := by
      simpa only [map_ofNat,map_zero] using
        congrArg (C : ZMod 17 →+* (ZMod 17)[X]) (show (17:ZMod 17)=0 by decide)
    linear_combination -(X^2+6*X+9)*h
  have noroot (z : ℚ_[17]) : z^3+10*z+1≠0 := by
    intro hz
    have nb : ‖z‖ ≤ 1 := by
      by_contra! big
      have eqn : z^3= -(10*z+1) := by linear_combination hz
      have b := Padic.nonarchimedean (10*z) (1 : ℚ_[17])
      have nn : ‖(10:ℚ_[17])‖=1 := Padic.norm_natCast_eq_one_iff.mpr (by decide : Nat.Coprime 17 10)
      rw [norm_mul,nn,one_mul,norm_one,max_eq_left big.le] at b
      have H := congrArg norm eqn; rw [norm_pow,norm_neg] at H
      nlinarith [sq_nonneg (‖z‖-1),mul_pos (sub_pos.mpr big) (show 0<‖z‖^2+‖z‖ by positivity)]
    let w : ℤ_[17] := ⟨z,nb⟩
    have e : w^3+10*w+1=0 := Subtype.ext (by change z^3+10*z+1=0; exact hz)
    have hh := congrArg (PadicInt.toZMod (p := 17)) e
    exact f17 _ (by simpa [map_ofNat] using hh)
  let G : (ℤ_[17])[X] := X^3-8*X+15
  have eval : aeval (-4:ℤ_[17]) G= -17 := by norm_num [G,map_ofNat]
  have deriv : aeval (-4:ℤ_[17]) G.derivative=40 := by norm_num [G,derivative_X_pow,map_ofNat]
  obtain ⟨w,hw,-,-⟩ := hensels_lemma (F := G) (a := (-4:ℤ_[17])) (by
    rw [eval,deriv,norm_neg,show ‖(40:ℤ_[17])‖=1 from PadicInt.norm_natCast_eq_one_iff.mpr
      (by decide : Nat.Coprime 17 40),one_pow]
    exact PadicInt.norm_natCast_lt_one_iff.mpr (dvd_refl 17))
  have hwi : w^3-8*w+15=0 := by simpa [G,map_ofNat] using hw
  have hwq : (w:ℚ_[17])^3-8*(w:ℚ_[17])+15=0 := by
    exact congrArg (fun b : ℤ_[17] => (b:ℚ_[17])) hwi
  let j := AdjoinRoot.liftAlgHom g (Algebra.ofId ℚ ℚ_[17]) (w:ℚ_[17]) (by
    simpa [g,map_ofNat] using hwq)
  constructor; intro σ
  let r := AdjoinRoot.root f
  have eqn : r^3+10*r+1=0 := by
    have ev : aeval r f=0 := by rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
    simpa [f,map_ofNat] using ev
  exact noroot _ (by simpa [map_ofNat] using congrArg (j.comp σ.toAlgHom) eqn)

end Polynomial
