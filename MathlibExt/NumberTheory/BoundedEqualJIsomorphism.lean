/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.FieldTheory.SeparableDegree
import Mathlib.Tactic

/-!
# Bounding a field of isomorphism from the common invariant

A single radical suffices, not two independently chosen coordinate scalings. In the
nonexceptional case its square is already in the ground field: the ratio of the two
coefficient ratios gives the required element.
-/

namespace MetaMathlibExt
open WeierstrassCurve Polynomial IntermediateField Module
noncomputable section
private lemma rootField {k : Type*} [Field k] {n : ℕ} (hn : (n : k) ≠ 0) {a : k} (ha : a ≠ 0) :
    ∃ K : IntermediateField k (AlgebraicClosure k), FiniteDimensional k K ∧
      Algebra.IsSeparable k K ∧ finrank k K ≤ n ∧ ∃ u : K, u ^ n = algebraMap k K a := by
  let F := AlgebraicClosure k
  have nz : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap k F a) (Nat.pos_of_ne_zero nz)
  let p : k[X] := X^n-C a
  have mon : p.Monic := monic_X_pow_sub_C _ nz
  have ev : aeval x p=0 := by simp [p,hx]
  have int : IsIntegral k x := ⟨p,mon,ev⟩
  have dvd := minpoly.dvd k x ev
  have sep : IsSeparable k x := (separable_X_pow_sub_C a hn ha).of_dvd dvd
  refine ⟨k⟮x⟯,adjoin.finiteDimensional int,
    (IntermediateField.isSeparable_adjoin_simple_iff_isSeparable (F:=k) (x:=x)).mpr sep,?_,
    ⟨x,mem_adjoin_simple_self k x⟩,?_⟩
  · rw [adjoin.finrank int,←natDegree_X_pow_sub_C a (n:=n)]
    exact natDegree_le_of_dvd dvd mon.ne_zero
  · apply Subtype.ext; exact hx

/-- **Equal short-model j-invariants bound the degree of a separable isomorphism field.**
Let $E,E'$ be elliptic curves in short Weierstrass form over a field $k$ of characteristic not $2$
or $3$, with $j(E)=j(E')$. Then there is a separable extension $K/k$ of degree at most $6$, $4$ or
$2$, according as $j(E)=0$, $j(E)=1728$ or neither, over which $E$ and $E'$ are isomorphic by a
Weierstrass change of variables.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 14,
Theorem 14.14, pp. 5–6, <https://math.mit.edu/classes/18.783/2019/LectureNotes14.pdf#page=5>.
The bound concerns the extension, not just isomorphism over a separably closed field. -/
public theorem equal_j_short_curves_have_isomorphism_field_of_bounded_degree {k : Type*}
    [Field k] [DecidableEq k] (two : (2 : k) ≠ 0) (three : (3 : k) ≠ 0)
    (E E' : WeierstrassCurve k) [E.IsShortNF] [E'.IsShortNF] [E.IsElliptic] [E'.IsElliptic]
    (same : E.j = E'.j) : ∃ K : IntermediateField k (AlgebraicClosure k),
      FiniteDimensional k K ∧ Algebra.IsSeparable k K ∧
      finrank k K ≤ (if E.j = 0 then 6 else if E.j = 1728 then 4 else 2) ∧
      ∃ C : VariableChange K, C • E'.baseChange K = E.baseChange K := by
  let A := E.a₄; let B := E.a₆; let a := E'.a₄; let b := E'.a₆
  have coeffs (W : WeierstrassCurve k) [W.IsShortNF] [W.IsElliptic] :
      4*W.a₄^3+27*W.a₆^2≠0 := by
    intro z; apply W.Δ'.ne_zero; rw [coe_Δ',Δ_of_isShortNF,z,mul_zero]
  have D := coeffs E; have d := coeffs E'
  have c6912 : (6912:k) ≠ 0 := by
    convert mul_ne_zero (pow_ne_zero 8 two) (pow_ne_zero 3 three) using 1; norm_num
  have hEq : A^3*b^2=a^3*B^2 := by
    rw [j_of_isShortNF,j_of_isShortNF,div_eq_div_iff D d] at same
    change E.a₄^3*E'.a₆^2 = E'.a₄^3*E.a₆^2
    apply mul_left_cancel₀ (mul_ne_zero c6912 (pow_ne_zero 3 three))
    linear_combination same
  have z0 : E.j=0 ↔ A=0 := by simp [j_of_isShortNF,A,D,c6912]
  have v1728 : E.j=1728 ↔ B=0 := by
    rw [j_of_isShortNF,div_eq_iff D]; dsimp [B]; constructor
    · intro h; have H : (2:k)^6*3^6*E.a₆^2=0 := by linear_combination -h
      simpa [two,three] using H
    · rintro h; rw [h]; ring
  have build (K : IntermediateField k (AlgebraicClosure k)) (u : K) (un : u≠0)
      (hA : algebraMap k K a=u^4*algebraMap k K A)
      (hB : algebraMap k K b=u^6*algebraMap k K B) :
      ∃ C : VariableChange K, C • E'.baseChange K=E.baseChange K := by
    refine ⟨⟨Units.mk0 u un,0,0,0⟩,?_⟩
    apply WeierstrassCurve.ext
    · simp [baseChange,WeierstrassCurve.map,variableChange_a₁]
    · simp [baseChange,WeierstrassCurve.map,variableChange_a₂,a₂_of_isShortNF]
    · simp [baseChange,WeierstrassCurve.map,variableChange_a₃]
    · simpa [baseChange,WeierstrassCurve.map,variableChange_a₄] using
        (show (u^4)⁻¹*algebraMap k K a=algebraMap k K A by rw [hA]; field_simp)
    · simpa [baseChange,WeierstrassCurve.map,variableChange_a₆] using
        (show (u^6)⁻¹*algebraMap k K b=algebraMap k K B by rw [hB]; field_simp)
  change 4*A^3+27*B^2≠0 at D; change 4*a^3+27*b^2≠0 at d
  by_cases az : A=0
  · have bn : B≠0 := by intro e; simp [az,e] at D
    have az' : a=0 := by simpa [az,bn] using hEq.symm
    have bn' : b≠0 := by intro e; simp [az',e] at d
    obtain ⟨K,dim,sep,le,u,hu⟩ := rootField (n:=6)
      (by convert mul_ne_zero two three using 1; norm_num) (div_ne_zero bn' bn)
    refine ⟨K,dim,sep,by simpa [z0.mpr az] using le,build K u ?_ (by simp [az,az']) ?_⟩
    · intro e
      apply ((_root_.map_ne_zero (algebraMap k K)).mpr (div_ne_zero bn' bn))
      rw [←hu,e]; norm_num
    · rw [hu,←map_mul,div_mul_cancel₀ _ bn]
  by_cases bz : B=0
  · have bz' : b=0 := by simpa [bz,az] using hEq
    have an : a≠0 := by intro e; simp [bz',e] at d
    obtain ⟨K,dim,sep,le,u,hu⟩ := rootField (n:=4)
      (by convert pow_ne_zero 2 two using 1; norm_num) (div_ne_zero an az)
    refine ⟨K,dim,sep,by rw [ite_eq_right (mt z0.mp az),ite_eq_left (v1728.mpr bz)]; exact le,
      build K u ?_ ?_ (by simp [bz,bz'])⟩
    · intro e
      apply ((_root_.map_ne_zero (algebraMap k K)).mpr (div_ne_zero an az))
      rw [←hu,e]; norm_num
    · rw [hu,←map_mul,div_mul_cancel₀ _ az]
  have an : a≠0 := by
    intro e; have bb : b=0 := by simpa [e,az] using hEq
    simp [e,bb] at d
  have bn : b≠0 := by intro e; simp [e,bz,an] at hEq
  let c := b*A/(a*B)
  have cn : c≠0 := div_ne_zero (mul_ne_zero bn az) (mul_ne_zero an bz)
  have ca : a=c^2*A := by dsimp [c]; field_simp; linear_combination -hEq
  have cb : b=c^3*B := by dsimp [c]; field_simp; linear_combination -hEq
  obtain ⟨K,dim,sep,le,u,hu⟩ := rootField (n:=2) two cn
  refine ⟨K,dim,sep,by simpa [mt z0.mp az,mt v1728.mp bz] using le,build K u ?_ ?_ ?_⟩
  · intro e; apply ((_root_.map_ne_zero (algebraMap k K)).mpr cn); rw [←hu,e]; norm_num
  · rw [ca,map_mul,map_pow,←hu]; ring
  · rw [cb,map_mul,map_pow,←hu]; ring

end
end MetaMathlibExt
