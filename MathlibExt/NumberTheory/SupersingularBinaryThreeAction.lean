/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.EllipticCurve.VariableChangeStabilizer
public import MathlibExt.AlgebraicGeometry.EllipticCurve.TorsionZModProd
public import MathlibExt.AlgebraicGeometry.EllipticCurve.LevelThreeModulus
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Algebra.Module.ZMod
import Mathlib.Tactic

/-!
# Three-torsion on the binary supersingular cubic

## References

* J. S. Milne, *Elliptic Curves*, second edition, IV, Remark 7.14(b).
-/

namespace WeierstrassCurve
open Polynomial Matrix
open scoped MatrixGroups
variable {K : Type*} [Field K] [CharP K 2] [IsAlgClosed K] [DecidableEq K]
private abbrev E (K : Type*) [Field K] := deuringCurve (0:K) 1
private abbrev S (K : Type*) [Field K] := MulAction.stabilizer (VariableChange K) (E K)
private abbrev T (K : Type*) [Field K] [DecidableEq K] :=
  Submodule.torsionBy ℤ (E K).toAffine.Point (3:ℤ)
private abbrev k := ZMod 3
private abbrev V := Fin 2 → k
private abbrev G := GL (Fin 2) k
private abbrev SG := SL(2,k)
omit [IsAlgClosed K] [DecidableEq K] in
private lemma two : (2:K)=0 := CharP.cast_eq_zero _ 2
omit [IsAlgClosed K] [DecidableEq K] in
private lemma three : (3:K)=1 := by linear_combination (two (K := K))
omit [IsAlgClosed K] [DecidableEq K] in
private instance sbtaInst1 : (E K).IsElliptic := ⟨by
  have e : (27:K)=1 := by linear_combination 13*(two (K := K))
  simp [E,deuringCurve_Δ,e]⟩
omit [IsAlgClosed K] [DecidableEq K] in
private lemma ns (x y : K) : (E K).toAffine.Nonsingular x y ↔ y^2+y=x^3 := by
  rw [←Affine.equation_iff_nonsingular,Affine.equation_iff]; simp [E,deuringCurve]
omit [IsAlgClosed K] in
private lemma tors (x y : K) (h : (E K).toAffine.Nonsingular x y) :
    Affine.Point.some x y h ∈ T K ↔ x^4=x := by
  rw [Submodule.mem_torsionBy_iff,Affine.Point.smul_some_eq_zero_iff,ψ_three,evalEval_C,eval_Ψ₃]
  simp only [E,deuringCurve_b₂,deuringCurve_b₄,deuringCurve_b₆,deuringCurve_b₈,three,
    zero_mul,mul_zero,one_pow,mul_one,one_mul,add_zero]
  rw [←CharTwo.neg_eq x,←sub_eq_add_neg,sub_eq_zero]; simp [CharTwo.neg_eq]
omit [IsAlgClosed K] [DecidableEq K] in
private lemma cube (C : VariableChange K) : C∈S K ↔
    (C.u:K)^3=1 ∧ C.r=C.s^2 ∧ C.s=C.r^2 ∧ C.t^2+C.t=C.r^3 := by
  change C • E K = E K ↔ _
  have U : ((C.u⁻¹:Kˣ):K)≠0 := C.u⁻¹.ne_zero
  have u3 : ((C.u⁻¹:Kˣ):K)^3=1 ↔ (C.u:K)^3=1 := by rw [Units.val_inv_eq_inv_val,inv_pow,inv_eq_one]
  rw [WeierstrassCurve.ext_iff]
  simp only [variableChange_a₁,variableChange_a₂,variableChange_a₃,variableChange_a₄,
    variableChange_a₆,E,deuringCurve,two,three,zero_mul,one_mul,mul_zero,mul_one,zero_add,
    add_zero,sub_zero,true_and,mul_eq_zero,
    false_or,u3,sub_eq_zero,pow_ne_zero 2 U,pow_ne_zero 4 U,pow_ne_zero 6 U]
  constructor <;> rintro ⟨h₁,h₂,h₃,h₄⟩
  · exact ⟨h₂,h₁,by linear_combination -h₃,by linear_combination -h₄⟩
  · exact ⟨h₂,h₁,by linear_combination -h₃,by linear_combination -h₄⟩

private abbrev U₃ (K : Type*) [Field K] := {u : K // u^3=1}
private abbrev S₄ (K : Type*) [Field K] := {s : K // s^4=s}
private abbrev Y₂ (a : K) := {t : K // t^2+t=a}
omit [DecidableEq K] in
private lemma fiberCard (a : K) : Nat.card (Y₂ a)=2 := by
  classical
  let f := (X^2+X-C a : K[X]); have deg : f.natDegree=2 := by dsimp [f]; compute_degree!
  have nz : f≠0 := fun h => by simp [h] at deg
  have sep : f.Separable := by
    use 0,1; simp [f,derivative_sub,derivative_add,derivative_pow,two]
  let e := Equiv.subtypeEquivRight (fun t : K => show t^2+t=a ↔ t∈f.rootSet K by
    rw [mem_rootSet_of_ne nz]; simp [f,sub_eq_zero])
  rw [Nat.card_congr e,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree sep
      (IsAlgClosed.splits _),deg]
omit [DecidableEq K] in
private lemma scard : Nat.card (S K)=24 := by
  classical
  have su : Nat.card (U₃ K)=3 := by
    let f := (X^3-1 : K[X]); have deg : f.natDegree=3 := by dsimp [f]; compute_degree!
    have nz : f≠0 := fun e => by simp [e] at deg
    have sep : f.Separable := by
      simpa [f] using separable_X_pow_sub_C (n := 3) (1:K) (three.trans_ne one_ne_zero) one_ne_zero
    let e := Equiv.subtypeEquivRight (fun u : K => show u^3=1 ↔ u∈f.rootSet K by
      rw [mem_rootSet_of_ne nz]; simp [f,sub_eq_zero])
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree sep
      (IsAlgClosed.splits _),deg]
  have ss : Nat.card (S₄ K)=4 := by
    let f := (X^4-X : K[X]); have deg : f.natDegree=4 := by dsimp [f]; compute_degree!
    have nz : f≠0 := fun e => by simp [e] at deg
    have sep : f.Separable := galois_poly_separable 2 4 (by decide)
    let e := Equiv.subtypeEquivRight (fun u : K => show u^4=u ↔ u∈f.rootSet K by
      rw [mem_rootSet_of_ne nz]; simp [f,sub_eq_zero])
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,card_rootSet_eq_natDegree sep
      (IsAlgClosed.splits _),deg]
  let pars := (u : U₃ K) × (s : S₄ K) × Y₂ ((s.val^2)^3)
  let e : S K ≃ pars := {
    toFun := fun ⟨C,hC⟩ => by
      obtain ⟨u,r,s,t⟩ := (cube C).mp hC
      exact ⟨⟨C.u,u⟩,⟨C.s,by rw [show (4:ℕ)=2*2 by decide,pow_mul,←r,←s]⟩,⟨C.t,r ▸ t⟩⟩
    invFun := fun ⟨u,s,t⟩ => by
      have nz : u.val≠0 := fun e => by have := u.2; simp [e] at this
      let C : VariableChange K := ⟨Units.mk0 _ nz,s.val^2,s.val,t.val⟩
      exact ⟨C,(cube C).mpr ⟨u.2,rfl,by
        change s.val=(s.val^2)^2; rw [←pow_mul]; exact s.2.symm,t.2⟩⟩
    left_inv := fun ⟨C,hC⟩ => Subtype.ext
      (VariableChange.ext (Units.ext rfl) (cube C |>.mp hC).2.1.symm rfl rfl)
    right_inv := fun _ => rfl }
  have : Finite (U₃ K) := (Nat.card_pos_iff.mp (su ▸ (by decide : 0<3))).2
  have : Finite (S₄ K) := (Nat.card_pos_iff.mp (ss ▸ (by decide : 0<4))).2
  have (a : K) : Finite (Y₂ a) := (Nat.card_pos_iff.mp (fiberCard a ▸ (by decide : 0<2))).2
  let := Fintype.ofFinite (U₃ K); let := Fintype.ofFinite (S₄ K)
  rw [Nat.card_congr e]; simp [pars,Nat.card_sigma,fiberCard,←Nat.card_eq_fintype_card,su,ss]

private noncomputable def onT (C : S K) : T K ≃+ T K :=
  let α := stabilizerAddEquiv (E K) C
  { toFun := fun P => ⟨α P,by
      change (3:ℤ) • α P.val=0; rw [←map_zsmul,(show (3:ℤ) • P.val=0 from P.2),map_zero]⟩
    invFun := fun P => ⟨α.symm P,by
      change (3:ℤ) • α.symm P.val=0; rw [←map_zsmul,(show (3:ℤ) • P.val=0 from P.2),map_zero]⟩
    left_inv := fun P => Subtype.ext (α.symm_apply_apply _)
    right_inv := fun P => Subtype.ext (α.apply_symm_apply _)
    map_add' := fun x y => Subtype.ext (α.map_add _ _) }
omit [CharP K 2] [IsAlgClosed K] in
private lemma onT_one (P : T K) : onT 1 P=P := by
  apply Subtype.ext; change stabilizerAddEquiv (E K) 1 P.val=P.val
  cases P.val with
  | zero => exact map_zero _
  | some x y h => rw [stabilizerAddEquiv_some]; simp [VariableChange.one_def]
private def xy : (E K).toAffine.Point → Option (K × K)
  | .zero => none
  | .some x y _ => some (x,y)
omit [CharP K 2] [IsAlgClosed K] in
private lemma coord (C : S K) (P : (E K).toAffine.Point) :
    xy (stabilizerAddEquiv _ C P)=(xy P).map C.val.mapAffineCoordinates := by
  cases P with
  | zero => change xy (stabilizerAddEquiv _ C 0)=none; rw [map_zero]; rfl
  | some x y h => rw [stabilizerAddEquiv_some]; rfl
omit [CharP K 2] [IsAlgClosed K] in
private lemma onT_mul (C D : S K) (P : T K) : onT (C*D) P=onT D (onT C P) := by
  have inj : Function.Injective (xy (K := K)) := by
    intro x y h; cases x <;> cases y <;> simp_all [xy]
  apply Subtype.ext; apply inj
  change xy (stabilizerAddEquiv _ (C*D) P.val)=
    xy (stabilizerAddEquiv _ D (stabilizerAddEquiv _ C P.val))
  rw [coord,coord,coord]; cases xy P.val with
  | none => rfl
  | some z => exact congrArg Option.some (VariableChange.mapAffineCoordinates_mul C.val D.val z)
private noncomputable def basisT : V ≃+ T K := by
  let Q := fun W : WeierstrassCurve K =>
    Nonempty (ZMod 3 × ZMod 3 ≃+ Submodule.torsionBy ℤ W.toAffine.Point (3:ℤ))
  have nt : Q ((E K).baseChange K) := nonempty_zmod_prod_addEquiv_torsionBy
    (E K) (K := K) (n := 3) (three.trans_ne one_ne_zero)
  have eq : (E K).baseChange K=E K := by simp [WeierstrassCurve.baseChange,E]
  rw [eq] at nt
  exact (LinearEquiv.piFinTwo k fun _ => k).toAddEquiv.trans (Classical.choice nt)
private noncomputable def lin (e : V ≃+ T K) : S K →* (V ≃ₗ[k] V) where
  toFun C := let α := e.trans ((onT C⁻¹).trans e.symm)
             α.toLinearEquiv (ZMod.map_smul α)
  map_one' := by
    apply LinearEquiv.ext; intro v
    change e.symm (onT ((1:S K)⁻¹) (e v))=v; simp [onT_one]
  map_mul' C D := by
    apply LinearEquiv.ext; intro v
    change e.symm (onT ((C*D)⁻¹) (e v))=e.symm (onT C⁻¹ (e (e.symm (onT D⁻¹ (e v)))))
    rw [_root_.mul_inv_rev,onT_mul,e.apply_symm_apply]
private noncomputable def packed : G ≃* (V ≃ₗ[k] V) :=
  Matrix.GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv k V)
private lemma faithful (e : V ≃+ T K) : Function.Injective (lin e) := by
  apply (injective_iff_map_eq_one _).mpr; intro C hc
  have fixes (P : T K) : onT C⁻¹ P=P := by
    have h := DFunLike.congr_fun hc (e.symm P)
    change e.symm (onT C⁻¹ (e (e.symm P)))=e.symm P at h
    simpa using e.symm.injective h
  let D := C⁻¹
  have test (x y : K) (h : y^2+y=x^3) (hx : x^4=x) :
      (D.val.u:K)^2*x+D.val.r=x ∧ (D.val.u:K)^3*y+(D.val.u:K)^2*D.val.s*x+D.val.t=y := by
    let P := Affine.Point.some x y ((ns x y).mpr h)
    have t := fixes ⟨P,(tors _ _ _).mpr hx⟩
    have eq := congrArg Subtype.val t; change stabilizerAddEquiv (E K) D P=P at eq
    change stabilizerAddEquiv _ _ (Affine.Point.some x y _) = Affine.Point.some x y _ at eq
    rw [stabilizerAddEquiv_some] at eq; exact Affine.Point.some.inj eq
  have ⟨r,t⟩ := test 0 0 (by simp) (by simp); simp only [mul_zero,zero_add] at r t
  have ⟨y,hy⟩ := (Nat.card_pos_iff.mp (show 0<Nat.card (Y₂ (1:K)) by rw [fiberCard]; decide)).1
  have ⟨u,_,s,_⟩ := (cube D.val).mp D.2
  have sq := (test 1 y (by simpa using hy) (by simp)).1; simp only [mul_one,r,add_zero] at sq
  have U : (D.val.u:K)=1 := by linear_combination u-(D.val.u:K)*sq
  have one : D=1 := Subtype.ext (VariableChange.ext (Units.ext U) r (by
     change D.val.s=0; simpa [r] using s) t)
  exact inv_eq_one.mp one

private def upper (z : k) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,z;0,1] (by simp [det_fin_two])
private def lower (z : k) : G :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1,0;z,1] (by simp [det_fin_two])
omit [DecidableEq K] in
private lemma full (ρ : S K →* G) (inj : Function.Injective ρ) :
    ρ.range=(SpecialLinearGroup.toGL : SG →* G).range := by
  classical
  have cardG : Nat.card G=48 := by rw [Matrix.card_GL_field]; decide +kernel
  have cardH : Nat.card ρ.range=24 :=
    (Nat.card_congr (MonoidHom.ofInjective inj).symm.toEquiv).trans scard
  have idx := ρ.range.index_mul_card; rw [cardG,cardH] at idx
  have two : ρ.range.index=2 := by omega
  have U (z : k) : upper z ∈ ρ.range := by
    have h := ρ.range.sq_mem_of_index_two two (upper (-z))
    convert h using 1; exact (by decide +kernel : ∀ z : k, upper z = upper (-z)^2) z
  have L (z : k) : lower z ∈ ρ.range := by
    have h := ρ.range.sq_mem_of_index_two two (lower (-z))
    convert h using 1; exact (by decide +kernel : ∀ z : k, lower z = lower (-z)^2) z
  have inc : (SpecialLinearGroup.toGL : SG →* G).range≤ρ.range := by
    rintro _ ⟨A,rfl⟩
    have all : ∀ M : Matrix (Fin 2) (Fin 2) k, M.det=1 → ∃ a b c d : k,
        M=(upper a).val*(lower b).val*(upper c).val*(lower d).val := by decide +kernel
    obtain ⟨a,b,c,d,eq⟩ := all A.val A.2
    have ident : A.toGL=upper a*lower b*upper c*lower d := Units.ext eq
    rw [ident]; exact ρ.range.mul_mem (ρ.range.mul_mem (ρ.range.mul_mem (U _) (L _)) (U _)) (L _)
  have cardSpecial : Nat.card SG=24 := by rw [Matrix.card_SL_field]; decide +kernel
  symm; exact Subgroup.eq_of_le_of_card_ge inc (by
    rw [←Nat.card_congr (MonoidHom.ofInjective (SpecialLinearGroup.toGL_injective
      (n := Fin 2) (R := k))).toEquiv,cardH,cardSpecial])

/-- **Three-torsion realizes the 24 pointed changes of the binary cubic as a special linear group.**
For the smooth curve $y^2+y=x^3$ over an algebraically closed field of characteristic two,
the changes act on its actual three-torsion. We use inverse variable changes, since coordinate
transport is a right action.

Source: J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/EC2.pdf), second
edition, IV, Remark 7.14(b), p. 140. The coordinate parameters, fixed-field equations and
explicit verification of the image are derived here. -/
public theorem supersingular_binary_cubic_three_torsion_action (K : Type*) [Field K]
    [CharP K 2] [IsAlgClosed K] [DecidableEq K] :
    let W := deuringCurve (0:K) 1
    let H := MulAction.stabilizer (VariableChange K) W
    let T := Submodule.torsionBy ℤ W.toAffine.Point (3:ℤ)
    (∀ C : VariableChange K, C ∈ H ↔ (C.u:K)^3=1 ∧ C.r=C.s^2 ∧ C.s=C.r^2 ∧ C.t^2+C.t=C.r^3) ∧
      (∀ x y : K, ∀ h : W.toAffine.Nonsingular x y,
        Affine.Point.some x y h ∈ T ↔ x^4=x ∧ y^4=y) ∧
      Nat.card H=24 ∧ (∃ C D : H, C*D≠D*C) ∧ ∃ (e : (Fin 2 → ZMod 3) ≃+ T) (π : H ≃* SL(2,ZMod 3)),
        ∀ C v, (e ((π C).val *ᵥ v)).val = stabilizerAddEquiv W C⁻¹ (e v).val := by
  intro W H T; refine ⟨cube,?_,scard,?_⟩
  · intro x y h; rw [tors]; refine ⟨fun hx => ⟨hx,?_⟩,And.left⟩
    have hy := (ns x y).mp h
    have ex : x^6=x^3 := by linear_combination x^2*hx
    have sq := congrArg (fun z : K => z^2) hy
    linear_combination sq-hy+ex-y^3*(two (K := K))
  · let e : V ≃+ T := basisT
    let ρ := packed.symm.toMonoidHom.comp (lin e)
    have inj := packed.symm.injective.comp (faithful e)
    let f : H ≃* ρ.range := MonoidHom.ofInjective inj
    let g := MonoidHom.ofInjective (SpecialLinearGroup.toGL_injective (n := Fin 2) (R := k))
    let π := f.trans ((MulEquiv.subgroupCongr (full ρ inj)).trans g.symm)
    have noncomm : ∃ X Y : H, X*Y≠Y*X := by
      let A : SG := ⟨!![1,1;0,1],by simp [det_fin_two]⟩
      let B : SG := ⟨!![1,0;1,1],by simp [det_fin_two]⟩
      refine ⟨π.symm A,π.symm B,fun eq => ?_⟩
      have he := congrArg π eq; rw [map_mul,map_mul,π.apply_symm_apply,π.apply_symm_apply] at he
      exact (by decide +kernel : A*B≠B*A) he
    refine ⟨noncomm,e,π,?_⟩; intro C v
    have h : (π C).toGL=ρ C := congrArg Subtype.val (g.apply_symm_apply _)
    have eq := congrArg packed h
    change (packed (π C).toGL)=(packed (packed.symm (lin e C))) at eq
    rw [packed.apply_symm_apply] at eq
    have hit := DFunLike.congr_fun eq v
    change (π C).val *ᵥ v=e.symm (onT C⁻¹ (e v)) at hit
    rw [hit,e.apply_symm_apply]; rfl

end WeierstrassCurve
