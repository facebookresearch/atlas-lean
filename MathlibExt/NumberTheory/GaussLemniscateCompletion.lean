/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import MathlibExt.AlgebraicGeometry.EllipticCurve.PointCount
import Mathlib.Tactic

/-!
# Counting the missing points of Gauss's lemniscate

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV §9.
-/

namespace WeierstrassCurve.Affine
variable {k : Type*} [Field k] [NeZero (2 : k)]
private abbrev A (k : Type*) [Field k] := {v : k × k // v.1 ^ 2 + v.2 ^ 2 + v.1 ^ 2 * v.2 ^ 2 = 1}
private abbrev B (k : Type*) [Field k] := {v : k × k // v.2 ^ 2 = v.1 ^ 3 + 4 * v.1}
private abbrev W (k : Type*) [Field k] : Affine k := ⟨0,0,0,4,0⟩
private abbrev good (x : B k) := x.val.1 ≠ 0 ∧ x.val.2 ≠ 0 ∧ x.val.1≠ -2
private abbrev U (k : Type*) [Field k] := {v : A k // v.val.1 ≠ 0}
private abbrev V (k : Type*) [Field k] := {v : B k // good v}
private abbrev S (k : Type*) [Field k] := {i : k // i ^ 2 = -1}
private lemma four : (4 : k) ≠ 0 := by
  rw [show (4 : k) = 2 * 2 by norm_num]; exact mul_ne_zero two_ne_zero two_ne_zero
private lemma excluded {x y : k} (h : x ^ 2 + y ^ 2 + x ^ 2 * y ^ 2 = 1) (hn : x ≠ 0) :
    1-y ≠ 0 ∧ 1 + y ≠ 0 := by
  constructor <;> intro e
  · have : y = 1 := by linear_combination -e
    rw [this] at h
    exact mul_ne_zero (two_ne_zero (α := k)) (pow_ne_zero 2 hn) (by linear_combination h)
  · have : y = -1 := by linear_combination e
    rw [this] at h
    exact mul_ne_zero (two_ne_zero (α := k)) (pow_ne_zero 2 hn) (by linear_combination h)
private noncomputable def fw (v : U k) : V k := by
  obtain ⟨⟨⟨x,y⟩,h⟩,hn⟩ := v; change x ^ 2 + y ^ 2 + x ^ 2 * y ^ 2 = 1 at h; change x ≠ 0 at hn
  have d := (excluded h hn).1; have e := (excluded h hn).2
  let u := 2 * (1 + y) / (1-y); let z := 2 * u / x
  have u0 : u ≠ 0 := div_ne_zero (mul_ne_zero two_ne_zero e) d
  have un : u≠ -2 := by
    intro eq; dsimp [u] at eq; field_simp at eq
    exact (two_ne_zero (α := k)) (by linear_combination eq)
  refine ⟨⟨(u,z),?_⟩,u0,div_ne_zero (mul_ne_zero two_ne_zero u0) hn,un⟩
  change z ^ 2 = u ^ 3 + 4 * u; dsimp [z,u]; field_simp [hn,d]
  linear_combination -8 * h
private noncomputable def bw (v : V k) : U k := by
  obtain ⟨⟨⟨u,z⟩,h⟩,u0,z0,un⟩ := v; change z ^ 2 = u ^ 3 + 4 * u at h
  change u ≠ 0 at u0; change z ≠ 0 at z0; change u≠ -2 at un
  have d : u + 2 ≠ 0 := by intro e; apply un; linear_combination e
  refine ⟨⟨(2 * u / z,(u-2) / (u + 2)),?_⟩,div_ne_zero (mul_ne_zero two_ne_zero u0) z0⟩
  change (2 * u / z) ^ 2 + ((u-2) / (u + 2)) ^ 2 + (2 * u / z) ^ 2 * ((u-2) / (u + 2)) ^ 2 = 1
  field_simp [d,z0]; linear_combination -8 * u * h
private lemma fw_val (v : U k) : (fw v).val.val=
    (2 * (1 + v.val.val.2) / (1-v.val.val.2),
      2 * (2 * (1 + v.val.val.2) / (1-v.val.val.2)) / v.val.val.1) := rfl
private lemma bw_val (v : V k) : (bw v).val.val=
    (2 * v.val.val.1 / v.val.val.2,(v.val.val.1-2) / (v.val.val.1 + 2)) := rfl
private noncomputable def chart : U k ≃ V k where
  toFun := fw
  invFun := bw
  left_inv v := by
    apply Subtype.ext; apply Subtype.ext; rw [bw_val,fw_val]; obtain ⟨⟨⟨x,y⟩,h⟩,hn⟩ := v
    change x ^ 2 + y ^ 2 + x ^ 2 * y ^ 2 = 1 at h; change x ≠ 0 at hn; obtain ⟨d,e⟩ := excluded h hn
    apply Prod.ext <;> dsimp <;> field_simp [d,e,hn,four (k := k)]
    ring_nf; simp [two_ne_zero (α := k)]
  right_inv v := by
    apply Subtype.ext; apply Subtype.ext; rw [fw_val,bw_val]; obtain ⟨⟨⟨u,z⟩,h⟩,u0,z0,un⟩ := v
    change u ≠ 0 at u0; change z ≠ 0 at z0; change u≠ -2 at un
    have d : u + 2 ≠ 0 := by intro e; apply un; linear_combination e
    apply Prod.ext <;> dsimp <;> field_simp [u0,z0,d,four (k := k)] <;> ring_nf <;>
      simp [four (k := k)]
private noncomputable def ends : Bool ≃ {v : A k // ¬v.val.1 ≠ 0} := by
  classical
  let g : Bool → {v : A k // ¬v.val.1 ≠ 0} := fun b =>
    ⟨⟨(0,if b then 1 else -1),by cases b <;> simp⟩,by simp⟩
  apply Equiv.ofBijective g; constructor
  · intro u v h; have e := congrArg (fun z => z.val.val.2) h
    cases u <;> cases v <;> first | rfl | exfalso
    · change (-1 : k) = 1 at e; exact (two_ne_zero (α := k)) (by linear_combination -e)
    · change (1 : k) = -1 at e; exact (two_ne_zero (α := k)) (by linear_combination e)
  · rintro ⟨⟨⟨x,y⟩,h⟩,hn⟩; change ¬x ≠ 0 at hn; have := not_not.mp hn; subst x
    change 0 ^ 2 + y ^ 2 + 0 ^ 2 * y ^ 2 = 1 at h; have eq : y ^ 2 = (1 : k) ^ 2 := by simpa using h
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with e|e
    · exact ⟨true,Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))⟩
    · exact ⟨false,Subtype.ext (Subtype.ext (Prod.ext rfl e.symm))⟩
private noncomputable def badMap : (Unit ⊕ (S k ⊕ S k)) → {v : B k // ¬good v}
  | .inl _ => ⟨⟨(0,0),by simp⟩,by simp⟩
  | .inr (.inl i) => ⟨⟨(2 * i.val,0),by
      change (0 : k) ^ 2 = (2 * i.val) ^ 3 + 4 * (2 * i.val)
      linear_combination -8 * i.val * i.2⟩,by simp⟩
  | .inr (.inr i) => ⟨⟨(-2,4 * i.val),by
      change (4 * i.val) ^ 2 = (-2 : k) ^ 3 + 4 * (-2); linear_combination 16 * i.2⟩,by simp⟩
omit [NeZero (2 : k)] in
private lemma root_nz (i : S k) : i.val ≠ 0 := by intro h; have e := i.2; rw [h] at e; simp at e
private lemma bad_bij : Function.Bijective (badMap (k := k)) := by
  classical
  constructor
  · intro u v eq; have ex := congrArg (fun t => t.val.val.1) eq
    have ey := congrArg (fun t => t.val.val.2) eq
    rcases u with _|i|j <;> rcases v with _|i'|j' <;>
      simp only [badMap,Sum.inr.injEq,Sum.inl.injEq] at ex ey ⊢
    all_goals first
      | exact False.elim ((mul_ne_zero two_ne_zero (root_nz _)) ex)
      | exact False.elim ((mul_ne_zero two_ne_zero (root_nz _)) ex.symm)
      | exact False.elim ((neg_ne_zero.mpr two_ne_zero) ex)
      | exact False.elim ((neg_ne_zero.mpr two_ne_zero) ex.symm)
      | exact False.elim ((mul_ne_zero four (root_nz _)) ey)
      | exact False.elim ((mul_ne_zero four (root_nz _)) ey.symm)
      | exact Subtype.ext (mul_left_cancel₀ two_ne_zero ex)
      | exact Subtype.ext (mul_left_cancel₀ four ey)
  · rintro ⟨⟨⟨u,v⟩,h⟩,bad⟩
    change v ^ 2 = u ^ 3 + 4 * u at h; change ¬(u ≠ 0 ∧ v ≠ 0 ∧ u≠ -2) at bad
    by_cases uz : u = 0
    · subst u; have vz : v = 0 := by simpa using h
      subst v; exact ⟨.inl (),rfl⟩
    by_cases vz : v = 0
    · subst v; have e : u ^ 2 = -4 := by apply mul_left_cancel₀ uz; linear_combination -h
      refine ⟨.inr (.inl ⟨u / 2,?_⟩),Subtype.ext (Subtype.ext (Prod.ext ?_ rfl))⟩
      · field_simp; linear_combination e
      · change 2 * (u / 2) = u; field_simp
    · have un : u = -2 := by by_contra hn; exact bad ⟨uz,vz,hn⟩
      subst u; refine ⟨.inr (.inr ⟨v / 4,?_⟩),Subtype.ext (Subtype.ext (Prod.ext rfl ?_))⟩
      · field_simp [four]; linear_combination h
      · change 4 * (v / 4) = v; field_simp [four]
open scoped Classical in
private lemma rootCard [Fintype k] : Nat.card (S k) = if IsSquare (-1 : k) then 2 else 0 := by
  classical
  split_ifs with h
  · obtain ⟨r,hr⟩ := IsSquare.exists_sq _ h
    let i : S k := ⟨r,hr.symm⟩; have nz : r ≠ 0 := root_nz i
    let g := fun b : Bool => (⟨if b then r else -r,by cases b <;> simp [hr.symm]⟩ : S k)
    have eq := Equiv.ofBijective g (by
      constructor
      · intro b c e; have he := congrArg Subtype.val e
        cases b <;> cases c <;> first | rfl | exfalso
        · change -r = r at he; exact (mul_ne_zero (two_ne_zero (α := k)) nz)
            (by linear_combination -he)
        · change r = -r at he; exact (mul_ne_zero (two_ne_zero (α := k)) nz)
            (by linear_combination he)
      · intro y; have h := y.2.trans hr; rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h|h
        · exact ⟨true,Subtype.ext h.symm⟩
        · exact ⟨false,Subtype.ext h.symm⟩)
    simpa using (Nat.card_congr eq).symm
  · apply Nat.card_eq_zero.mpr; left; exact ⟨fun i => h ⟨i.val,by rw [←sq,i.2]⟩⟩

open scoped Classical in
/-- **The smooth elliptic model of Gauss's lemniscate adds four or zero rational points.**
Over a finite field of odd characteristic, let $A$ be the affine lemniscate $x^2+y^2+x^2y^2=1$ and
$E$ the curve $v^2=u^3+4u$. Then $E$, with its point at infinity, has $|A|+4$ points if $-1$ is a
square and $|A|$ points otherwise. On $x\ne0$ the map
$(x,y)\mapsto\bigl(\tfrac{2(1+y)}{1-y},\tfrac{4(1+y)}{x(1-y)}\bigr)$ is a bijection onto the points
of $E$ with $u\ne0,-2$ and $v\ne0$, with inverse
$(u,v)\mapsto\bigl(\tfrac{2u}{v},\tfrac{u-2}{u+2}\bigr)$.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV §9, p. 158, “Gauss 1814”. The chart equivalence and the coordinate
and cardinality corrections on the Weierstrass model are derived here. -/
public theorem gauss_lemniscate_smooth_completion_point_correction (k : Type*) [Field k]
    [Fintype k] [NeZero (2 : k)] :
    let E : Affine k := ⟨0,0,0,4,0⟩
    let A := {v : k × k // v.1 ^ 2 + v.2 ^ 2 + v.1 ^ 2 * v.2 ^ 2 = 1}
    (Nat.card E.Point = Nat.card A + if IsSquare (-1 : k) then 4 else 0) ∧
      ∃ e : {a : A // a.val.1 ≠ 0} ≃
          {v : k × k // E.Equation v.1 v.2 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ v.1 ≠ -2},
        (∀ a, (e a).val = (2 * (1 + a.val.val.2) / (1-a.val.val.2),
          2 * (2 * (1 + a.val.val.2) / (1-a.val.val.2)) / a.val.val.1)) ∧
        (∀ v, (e.symm v).val.val = (2 * v.val.1 / v.val.2,(v.val.1-2) / (v.val.1 + 2))) := by
  -- The chart covers only `x ≠ 0`. The count compares the complements separately: `A` has
  -- exactly two points with `x = 0` (`ends`), while the points of `E` missed by the chart are the
  -- point at infinity, `(0,0)`, and, when `i ^ 2 = -1` has solutions, `(2i,0)` and `(-2,4i)`
  -- (`bad_bij`). The two from each side cancel, leaving the correction of four or zero; no map is
  -- defined on the two points with `x = 0`.
  intro E A; classical
  have equation (u v : k) : E.Equation u v ↔ v ^ 2 = u ^ 3 + 4 * u := by simp [E,equation_iff]
  let b : V k ≃ {v : k × k // E.Equation v.1 v.2 ∧ v.1 ≠ 0 ∧ v.2 ≠ 0 ∧ v.1≠ -2} := {
    toFun := fun w => ⟨w.val.val,(equation ..).mpr w.val.2,w.2⟩
    invFun := fun w => ⟨⟨w.val,(equation ..).mp w.2.1⟩,w.2.2⟩ }
  refine ⟨?_,⟨chart.trans b,fun v => fw_val v,fun v => bw_val (b.symm v)⟩⟩
  have he : E.IsElliptic := by
    rw [WeierstrassCurve.isElliptic_iff]; apply isUnit_iff_ne_zero.mpr
    have eq : E.Δ = -(2 : k) ^ 12 := by
      simp [E,WeierstrassCurve.Δ,WeierstrassCurve.b₂,WeierstrassCurve.b₄,WeierstrassCurve.b₆,
        WeierstrassCurve.b₈]; ring
    rw [eq]; exact neg_ne_zero.mpr (pow_ne_zero _ two_ne_zero)
  have card := natCard_point_eq_natCard_affineSolutions_add_one (W := E)
  let eqB : {v : k × k // E.Equation v.1 v.2} ≃ B k :=
    Equiv.subtypeEquivRight (fun v => equation ..)
  rw [Nat.card_congr eqB] at card
  have splitA := Nat.card_congr (Equiv.sumCompl (fun v : A => v.val.1 ≠ 0))
  have splitB := Nat.card_congr (Equiv.sumCompl (fun v : B k => good v))
  have bad := Nat.card_congr (Equiv.ofBijective _ (bad_bij (k := k)))
  have extra := Nat.card_congr (ends (k := k)); have hchart := Nat.card_congr (chart (k := k))
  simp only [Nat.card_sum,show Nat.card Unit = 1 by simp,show Nat.card Bool = 2 by simp]
    at bad splitA splitB extra
  change Nat.card (U k) + Nat.card {v : A // ¬v.val.1 ≠ 0}=Nat.card A at splitA
  change Nat.card (V k) + Nat.card {v : B k // ¬good v}=Nat.card (B k) at splitB
  change 2 = Nat.card {v : A // ¬v.val.1 ≠ 0} at extra
  change 1 + (Nat.card (S k) + Nat.card (S k)) = Nat.card {v : B k // ¬good v} at bad
  rw [rootCard] at bad; by_cases h : IsSquare (-1 : k) <;>
    simp only [h,ite_true,ite_false] at bad ⊢ <;> omega
end WeierstrassCurve.Affine
