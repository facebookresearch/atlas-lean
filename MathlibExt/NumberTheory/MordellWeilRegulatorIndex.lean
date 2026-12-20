/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.EllipticCurve.Projective.Point
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.FreeModule.Finite.CardQuotient
import MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeil
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic

/-!
# The torsion normalization of the Mordell–Weil regulator

## References

* J. S. Milne, *Elliptic Curves*, second edition, Remark 10.6(b).
-/

namespace WeierstrassCurve
open Module Matrix
variable {M : Type*} [AddCommGroup M]
private abbrev T (M : Type*) [AddCommGroup M] := Submodule.torsion ℤ M
private abbrev Q (M : Type*) [AddCommGroup M] := M ⧸ T M
private abbrev spanP {r : ℕ} (v : Fin r → M) := Submodule.span ℤ (Set.range v)
private noncomputable abbrev G {r : ℕ} (B : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) (v : Fin r → M) :
    Matrix (Fin r) (Fin r) ℝ :=
  fun i j => B (v i) (v j)
private lemma disjoint_tor {r : ℕ} {v : Fin r → M} (li : LinearIndependent ℤ v) :
    Disjoint (spanP v) (T M) := by
  let b := Basis.span li
  let := Module.Free.of_basis b
  apply Submodule.disjoint_def.mpr; intro x hx hT
  obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff x).mp hT
  have hz : a.val • (⟨x,hx⟩ : spanP v)=0 := Subtype.ext ha
  have := (smul_eq_zero.mp hz).resolve_left (nonZeroDivisors.ne_zero a.2)
  exact congrArg Subtype.val this
private lemma index_eq {r : ℕ} (b : Basis (Fin r) ℤ (Q M)) (v : Fin r → M)
    (li : LinearIndependent ℤ v) :
    (spanP v).toAddSubgroup.index = Nat.card (T M) * (b.det (fun i => (T M).mkQ (v i))).natAbs := by
  classical
  let S := spanP v; let H := S.toAddSubgroup; let U := (T M).toAddSubgroup
  let π := (T M).mkQ; let u := fun i => π (v i); let S' := spanP u
  have dis := disjoint_tor li
  have lu : LinearIndependent ℤ u := li.map (f := π) (by rwa [Submodule.ker_mkQ])
  have mapH : H.map π.toAddMonoidHom=S'.toAddSubgroup := by
    change (S.map π).toAddSubgroup=S'.toAddSubgroup
    dsimp only [S,S',spanP,u]
    rw [Submodule.map_span,←Set.range_comp]; rfl
  have ker : π.toAddMonoidHom.ker=U := by ext x; exact Submodule.Quotient.mk_eq_zero _
  have ri : H.relIndex U=Nat.card (T M) := by
    have ds : Disjoint H U := by
      rw [disjoint_iff]; ext x; constructor
      · intro hx; exact (Submodule.disjoint_def.mp dis x hx.1 hx.2 : x=0)
      · intro hx; rw [show x=0 from hx]; exact zero_mem _
    rw [AddSubgroup.relIndex,AddSubgroup.addSubgroupOf_eq_bot.mpr ds,AddSubgroup.index_bot]; rfl
  have rs := AddSubgroup.relIndex_sup_left U H
  have rr := AddSubgroup.relIndex_mul_index (show H≤H⊔U from le_sup_left)
  rw [rs,ri] at rr
  have hm := H.index_map π.toAddMonoidHom
  have surj : Function.Surjective π.toAddMonoidHom := Submodule.Quotient.mk_surjective _
  rw [ker,AddMonoidHom.range_eq_top.mpr surj,AddSubgroup.index_top,mul_one,mapH] at hm
  have idx := AddSubgroup.index_eq_natAbs_det b S'.toAddSubgroup (Basis.span lu)
  have evec : (fun i => (((Basis.span lu) i : S') : Q M))=u := by
    funext i; exact congrArg Subtype.val (Basis.span_apply lu i)
  rw [evec] at idx
  exact rr.symm.trans (congrArg (Nat.card (T M) * ·) (hm.symm.trans idx))
private lemma congr_pair (B : M →ₗ[ℤ] M →ₗ[ℤ] ℝ) {x x' y y' : M}
    (hx : (T M).mkQ x = (T M).mkQ x') (hy : (T M).mkQ y = (T M).mkQ y') : B x y=B x' y' := by
  have zero (f : M →ₗ[ℤ] ℝ) {v : M} (h : v∈T M) : f v=0 := by
    obtain ⟨a,ha⟩ := (Submodule.mem_torsion_iff v).mp h
    change a.val • v = 0 at ha
    have he := congrArg f ha; rw [map_smul,map_zero] at he
    exact (smul_eq_zero.mp he).resolve_left (nonZeroDivisors.ne_zero a.2)
  have e := zero (B.flip y) ((Submodule.Quotient.eq _).mp hx)
  have d := zero (B x') ((Submodule.Quotient.eq _).mp hy)
  rw [map_sub,sub_eq_zero] at e d; exact e.trans d
private lemma gram_eq {r : ℕ} (B : M →ₗ[ℤ] M →ₗ[ℤ] ℝ)
    (b : Basis (Fin r) ℤ (Q M)) (w v : Fin r → M) (hw : ∀ i, (T M).mkQ (w i) = b i) :
    (G B v).det = ((b.det (fun i => (T M).mkQ (v i)) : ℤ):ℝ)^2*(G B w).det := by
  classical
  let π := (T M).mkQ; let u := fun i => π (v i); let C := b.toMatrix u
  let A := (Int.castRingHom ℝ).mapMatrix C
  let v' := fun i => ∑ j, C j i • w j
  have e (i) : π (v' i)=u i := by
    simp only [v',map_sum,map_smul,π,hw,C,Basis.toMatrix_apply]; exact b.sum_repr _
  have hmat : G B v= A.transpose * (G B w) * A := by
    ext i j; change B (v i) (v j)=_
    rw [congr_pair B (e i).symm (e j).symm]; simp only [v',map_sum,map_smul,LinearMap.sum_apply,
      LinearMap.smul_apply,Matrix.mul_apply,Matrix.transpose_apply,Finset.sum_mul,Finset.smul_sum]
    apply Finset.sum_congr rfl; intro l _; apply Finset.sum_congr rfl; intro k _
    change (C l j) • ((C k i) • (B (w k) (w l))) = ((C k i:ℤ):ℝ)*(B (w k) (w l))*((C l j:ℤ):ℝ)
    simp only [zsmul_eq_mul]; ring
  rw [hmat,Matrix.det_mul,Matrix.det_mul,Matrix.det_transpose,Basis.det_apply]
  have det : A.det=(C.det:ℝ) := ((Int.castRingHom ℝ).map_det C).symm
  rw [det]; change (C.det:ℝ)*_*(C.det:ℝ)=(C.det:ℝ)^2*_; ring
private lemma ratio {r : ℕ} [Module.Finite ℤ M] (B : M →ₗ[ℤ] M →ₗ[ℤ] ℝ)
    (b : Basis (Fin r) ℤ (Q M)) (w v : Fin r → M) (hw : ∀ i, (T M).mkQ (w i) = b i)
    (li : LinearIndependent ℤ v) :
    (G B v).det / ((spanP v).toAddSubgroup.index:ℝ)^2 = (G B w).det / (Nat.card (T M):ℝ)^2 := by
  let u := fun i => (T M).mkQ (v i); let S := spanP u
  have lu : LinearIndependent ℤ u := li.map (f := (T M).mkQ) (by
    rw [Submodule.ker_mkQ]; exact disjoint_tor li)
  let B' := Basis.span lu; let := Module.Free.of_basis b; let := Module.Finite.of_basis b
  have rank : finrank ℤ S=finrank ℤ (Q M) :=
    (finrank_eq_card_basis B').trans (finrank_eq_card_basis b).symm
  let := S.finiteQuotientOfFreeOfRankEq rank
  let : Finite (Q M ⧸ S.toAddSubgroup) := (inferInstance : Finite (Q M ⧸ S))
  have idx := AddSubgroup.index_eq_natAbs_det b S.toAddSubgroup B'
  have evec : (fun i => ((B' i : S) : Q M))=u := by
    funext i; exact congrArg Subtype.val (Basis.span_apply lu i)
  rw [evec] at idx
  have nz : (b.det u) ≠ 0 := by
    intro h; rw [h,Int.natAbs_zero] at idx
    exact AddSubgroup.index_ne_zero_of_finite idx
  have tors : Finite (T M) := Module.finite_of_fg_torsion _
    (show Module.IsTorsion ℤ (T M) from Submodule.torsion_isTorsion ..)
  have tn : (Nat.card (T M):ℝ) ≠ 0 := by
    exact_mod_cast (Nat.card_ne_zero.mpr ⟨inferInstance,tors⟩ : Nat.card (T M)≠0)
  rw [index_eq b v li,gram_eq B b w v hw]; push_cast
  change _ / ((Nat.card (T M):ℝ)*((b.det u).natAbs:ℝ))^2=_
  rw [Nat.cast_natAbs,Int.cast_abs,mul_pow,sq_abs]
  field_simp [tn,show ((b.det u:ℤ):ℝ)≠0 by exact_mod_cast nz]; ring

/-- **The normalized Mordell–Weil Gram determinant is independent of the generators.**
Let $E$ be an elliptic curve over $\mathbb Q$, $A=E(\mathbb Q)$ its group of rational points,
$T=A_{\rm tors}$ its torsion subgroup, $(b_1,\dots,b_r)$ a basis of $A/T$ (any rank $r$,
including $r=0$) and $B$ any real-valued biadditive pairing on $A$. Then the basis lifts to
points $w_1,\dots,w_r$ of $A$, and for every such lift $w$ and every linearly independent family
$v_1,\dots,v_r$ in $A$,
$$
\frac{\det(B(v_i,v_j))}{[A:\sum_i\mathbb Z v_i]^2}=\frac{\det(B(w_i,w_j))}{|T|^2},
$$
where the index on the left is taken in the full group $A$, not in $A/T$ (for $r=0$ the
determinants are $1$, and the right side is $1/|T|^2$).

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV §10, Remark 10.6(b), p. 166. Milne uses the Néron–Tate pairing; the version for an
arbitrary pairing is derived here. -/
public theorem mordell_weil_regulator_index_torsion_normalization (E : WeierstrassCurve ℚ)
    [E.IsElliptic] : let A := WeierstrassCurve.Projective.Point E
    let T := Submodule.torsion ℤ A
    ∀ {r : ℕ} (b : Basis (Fin r) ℤ (A ⧸ T)) (B : A →ₗ[ℤ] A →ₗ[ℤ] ℝ),
    (∃ w : Fin r → A, ∀ i, T.mkQ (w i) = b i) ∧
      ∀ w : Fin r → A, (∀ i, T.mkQ (w i) = b i) →
      ∀ v : Fin r → A, LinearIndependent ℤ v →
        Matrix.det (fun i j : Fin r => B (v i) (v j)) /
            ((Submodule.span ℤ (Set.range v)).toAddSubgroup.index:ℝ)^2 =
          Matrix.det (fun i j : Fin r => B (w i) (w j)) / (Nat.card T:ℝ)^2 := by
  intro A T r b B
  let : AddGroup.FG A := MathlibExt.AlgebraicGeometry.EllipticCurve.MordellWeilWanted.mordellWeil E
  let : Module.Finite ℤ A := Module.Finite.iff_addGroup_fg.mpr inferInstance
  choose w hw using fun i => Submodule.Quotient.mk_surjective T (b i)
  exact ⟨⟨w,hw⟩, fun w hw v li => ratio B b w v hw li⟩
end WeierstrassCurve
