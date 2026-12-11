/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionCardinality
public import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.LinearCombination

/-!
# A three-torsion field in characteristic seven

## References

* A. Sutherland, *18.783 Elliptic Curves*, Fall 2025, Lecture 23, §23.8.
-/

namespace WeierstrassCurve
open Polynomial
open scoped Polynomial
local instance ttcsInst1 : Fact (Nat.Prime 7) := ⟨by decide⟩
private noncomputable def poly7 : (ZMod 7)[X] := X^3-X^2+3*X+2

private lemma degree7 : poly7.natDegree = 3 := by unfold poly7; compute_degree!
private lemma irr7 : Irreducible poly7 := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · simp [degree7]
  · intro x; simp only [IsRoot.def,poly7,eval_add,eval_sub,eval_pow,eval_X,eval_mul,eval_ofNat]
    exact (by decide : ∀ t : ZMod 7, ¬t^3-t^2+3*t+2=0) x

/-- **Coordinates of the three-torsion on a curve in characteristic seven.**
Let $K$ be any field extending $\mathbb F_7$, and let $E/K$ be $y^2=x^3+x+3$. Besides
infinity, the points killed by three are $(-1,\pm1)$ and the points $(x,\pm(x-1))$ where
$x^3-x^2+3x+2=0$. In particular the first two points are defined over the prime field; all
coordinates in the second family are determined over the field of the corresponding abscissa.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 23](https://math.mit.edu/classes/18.783/2025/LectureNotes23.pdf), Fall 2025, Definition 23.32, p. 17, for the full torsion field. This explicit example is derived here using the three-division polynomial and the curve equation. -/
public theorem three_torsion_coordinates_seven {K : Type*} [Field K] [DecidableEq K]
    [Algebra (ZMod 7) K] (x y : K) :
    let W : WeierstrassCurve K := ⟨0, 0, 0, 1, 3⟩
    (∃ h : W.toAffine.Nonsingular x y, (3 : ℤ) • Affine.Point.some x y h = 0) ↔
      (x = -1 ∧ (y = 1 ∨ y = -1)) ∨
      (x ^ 3 - x ^ 2 + 3 * x + 2 = 0 ∧ (y = x - 1 ∨ y = -(x - 1))) := by
  intro W
  let g := algebraMap (ZMod 7) K
  have h7 : (7 : K) = 0 := calc
    (7 : K) = g 7 := (show g 7 = (7 : K) from map_natCast g 7).symm
    _ = g 0 := congrArg g (by decide : (7 : ZMod 7) = 0)
    _ = 0 := map_zero _
  have h3 : (3 : K) ≠ 0 := by
    have hg : g 3 ≠ g 0 := g.injective.ne (by decide)
    rwa [show g 3 = (3 : K) from map_natCast g 3, map_zero] at hg
  have hD : W.Δ ≠ 0 := by
    have hd : W.Δ = 3 := by simp [W,Δ,b₂,b₄,b₆,b₈]; linear_combination -565*h7
    rwa [hd]
  have eqn : W.toAffine.Nonsingular x y ↔ y^2=x^3+x+3 := by
    rw [← Affine.equation_iff_nonsingular_of_Δ_ne_zero hD,Affine.equation_iff]; simp [W]
  have hx : W.Ψ₃.eval x = 3*(x+1)*(x^3-x^2+3*x+2) := by
    simp [W,Ψ₃,b₂,b₄,b₆,b₈]; linear_combination (3*x-1)*h7
  have tor (h : W.toAffine.Nonsingular x y) : (3 : ℤ) • Affine.Point.some x y h = 0 ↔
      x = -1 ∨ x^3-x^2+3*x+2 = 0 := by
    rw [Affine.Point.smul_some_eq_zero_iff W h,ψ_three,evalEval_C,hx]
    simp [mul_eq_zero,h3,add_eq_zero_iff_eq_neg]
  constructor
  · rintro ⟨h,ht⟩; have he := eqn.mp h
    rcases (tor h).mp ht with e | e
    · subst x; exact Or.inl ⟨rfl,sq_eq_one_iff.mp (by linear_combination he)⟩
    · exact Or.inr ⟨e,sq_eq_sq_iff_eq_or_eq_neg.mp (by linear_combination he + e)⟩
  · rintro (⟨rfl,h | h⟩ | ⟨hc,h | h⟩) <;> subst y
    all_goals have hn : W.toAffine.Nonsingular _ _ :=
                eqn.mpr (by first | ring1 | linear_combination -hc)
    all_goals exact ⟨hn,(tor hn).mpr (by first | left; rfl | right; assumption)⟩

/-- **The full three-torsion field of the curve over the field of seven elements.**
Let $K/\mathbb F_7$ be finite of degree $n$. There are three roots in $K$ of the remaining
three-torsion abscissa equation $x^3-x^2+3x+2=0$ for $y^2=x^3+x+3$ if $3\mid n$, and none
otherwise. None of these roots is $1$ or $-1$. Thus each supplies two distinct ordinates,
and the smallest field of definition of all nine three-torsion points has $7^3$ elements.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 23](https://math.mit.edu/classes/18.783/2025/LectureNotes23.pdf), Fall 2025, Definition 23.32, p. 17, for the full torsion field. The explicit degree and the count over each finite extension are derived here. -/
public theorem three_torsion_field_F7_cubic (K : Type*) [Field K] [Finite K] [Algebra (ZMod 7) K] :
    Nat.card {x : K // x ^ 3 - x ^ 2 + 3 * x + 2 = 0} =
        (if 3 ∣ Module.finrank (ZMod 7) K then 3 else 0) ∧
      ∀ x : K, x ^ 3 - x ^ 2 + 3 * x + 2 = 0 → x ≠ 1 ∧ x ≠ -1 := by
  classical
  let := (⟨irr7⟩ : Fact (Irreducible poly7))
  let S := {x : K // x^3-x^2+3*x+2=0}
  have ev (x : K) : aeval x poly7 = x^3-x^2+3*x+2 := by
    simp [poly7,show (aeval x) (3 : (ZMod 7)[X]) = 3 from map_natCast (aeval x) 3,
      show (aeval x) (2 : (ZMod 7)[X]) = 2 from map_natCast (aeval x) 2]
  let e : (AdjoinRoot poly7 →ₐ[ZMod 7] K) ≃ S := {
    toFun := fun f => ⟨f (AdjoinRoot.root poly7), by
      rw [← ev]; exact AdjoinRoot.aeval_algHom_eq_zero _ _⟩
    invFun := fun x => AdjoinRoot.liftAlgHom poly7 (Algebra.ofId _ _) x.1 (by
      change aeval x.1 poly7 = 0; rw [ev]; exact x.2)
    left_inv := by intro f; apply AdjoinRoot.algHom_ext; exact AdjoinRoot.liftAlgHom_root ..
    right_inv := by intro x; apply Subtype.ext; exact AdjoinRoot.liftAlgHom_root .. }
  have hd : Module.finrank (ZMod 7) (AdjoinRoot poly7) = 3 :=
    finrank_quotient_span_eq_natDegree.trans degree7
  constructor
  · rw [← Nat.card_congr e]; split_ifs with h
    · rw [FiniteField.natCard_algHom_of_finrank_dvd (by rwa [hd]),hd]
    · have : IsEmpty (AdjoinRoot poly7 →ₐ[ZMod 7] K) := ⟨fun f => h (hd ▸
        (FiniteField.nonempty_algHom_iff_finrank_dvd.mp ⟨f⟩))⟩
      simp
  · intro x hx; let g := algebraMap (ZMod 7) K
    have n₃ : g 3 = (3 : K) := map_natCast g 3
    have n₂ : g 2 = (2 : K) := map_natCast g 2
    constructor <;> rintro rfl
    · apply (by decide : ¬((1:ZMod 7)^3-1^2+3*1+2=0)); apply g.injective
      simpa only [map_add,map_mul,map_one,map_sub,map_pow,map_zero,n₃,n₂] using hx
    · apply (by decide : ¬((-1:ZMod 7)^3-(-1)^2+3*(-1)+2=0)); apply g.injective
      simpa only [map_add,map_mul,map_one,map_neg,map_sub,map_pow,map_zero,n₃,n₂] using hx

/-- **Three-torsion cardinality throughout the finite extensions of the field of seven elements.**
For every finite extension $K/\mathbb F_7$ of degree $n$, let $E(K)$ denote the group of
points of $y^2=x^3+x+3$ over $K$, including the point at infinity. The number of points
$P\in E(K)$ with $3P=0$ is nine when $3$ divides $n$, and three otherwise.

Source: A. Sutherland, [*18.783 Elliptic Curves*, Lecture 23](https://math.mit.edu/classes/18.783/2025/LectureNotes23.pdf), Fall 2025, Definition 23.32, p. 17. This count is derived here from the explicit three-division equation. -/
public theorem card_three_torsion_seven (K : Type*) [Field K] [DecidableEq K] [Finite K]
    [Algebra (ZMod 7) K] :
    let W : WeierstrassCurve K := ⟨0, 0, 0, 1, 3⟩
    Nat.card {P : W.toAffine.Point // (3 : ℤ) • P = 0} =
      if 3 ∣ Module.finrank (ZMod 7) K then 9 else 3 := by
  intro W
  classical
  let C := {x : K // x^3-x^2+3*x+2=0}
  let X := Unit ⊕ C
  let ax : X → K := Sum.elim (fun _ => -1) Subtype.val
  let ay : X → K := Sum.elim (fun _ => 1) (fun r => r.1-1)
  have data := three_torsion_field_F7_cubic K
  have inj : Function.Injective ax := by
    rintro (_ | r) (_ | t) h
    · rfl
    · exact ((data.2 _ t.2).2 h.symm).elim
    · exact ((data.2 _ r.2).2 h).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  have ynz (x : X) : ay x ≠ 0 := by
    cases x with
    | inl => exact one_ne_zero
    | inr r => exact sub_ne_zero.mpr (data.2 _ r.2).1
  have h2 : (2 : K) ≠ 0 := by
    let g := algebraMap (ZMod 7) K; have h := g.injective.ne (by decide : (2 : ZMod 7) ≠ 0)
    rwa [show g 2 = (2 : K) from map_natCast g 2,map_zero] at h
  let T := {p : K × K // ∃ h : W.toAffine.Nonsingular p.1 p.2,
    (3 : ℤ) • Affine.Point.some p.1 p.2 h = 0}
  let f (v : X × Bool) : T := ⟨(ax v.1,if v.2 then ay v.1 else -ay v.1),by
    apply (three_torsion_coordinates_seven ..).mpr
    rcases v with ⟨(_ | r),(_ | _)⟩
    · exact Or.inl ⟨rfl,Or.inr rfl⟩
    · exact Or.inl ⟨rfl,Or.inl rfl⟩
    · exact Or.inr ⟨r.2,Or.inr rfl⟩
    · exact Or.inr ⟨r.2,Or.inl rfl⟩⟩
  have bij : Function.Bijective f := by
    constructor
    · rintro ⟨r,b⟩ ⟨t,c⟩ h
      obtain rfl : r=t := inj (congrArg (fun z : T => z.1.1) h)
      apply congrArg (Prod.mk r)
      have hh := congrArg (fun z : T => z.1.2) h
      have hn : ay r ≠ -ay r := by
        intro h; exact (mul_ne_zero h2 (ynz r)) (by rw [two_mul,← sub_neg_eq_add,←h,sub_self])
      cases b <;> cases c <;> simp_all [f]
    · rintro ⟨⟨x,y⟩,h⟩; rcases (three_torsion_coordinates_seven x y).mp h with
        ⟨rfl,rfl | rfl⟩ | ⟨hr,rfl | rfl⟩
      · exact ⟨(.inl (),true),rfl⟩
      · exact ⟨(.inl (),false),rfl⟩
      · exact ⟨(.inr ⟨x,hr⟩,true),rfl⟩
      · exact ⟨(.inr ⟨x,hr⟩,false),rfl⟩
  have ce := W.toAffine.nonsingularPointEquivSubtype (p := fun P => (3 : ℤ) • P = 0)
    (show (3 : ℤ) • (0 : W.toAffine.Point) = 0 from zsmul_zero _)
  rw [Nat.card_congr ce]; change Nat.card (Option T) = _
  have : Finite T := Finite.of_surjective _ bij.2
  rw [Finite.card_option,←Nat.card_congr (Equiv.ofBijective f bij),Nat.card_prod]
  dsimp only [X,C]; rw [Nat.card_sum,data.1,Nat.card_eq_fintype_card (α := Unit),
    Nat.card_eq_fintype_card (α := Bool)]
  split <;> decide

end WeierstrassCurve
