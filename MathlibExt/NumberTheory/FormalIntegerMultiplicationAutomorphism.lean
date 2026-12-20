/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.CerednikDrinfeld.SpecialFormalFunctor
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.PowerSeries.Substitution
import Mathlib.Tactic

/-!
# Signed multiplication on a one-parameter formal group

Use the dimension-one model of multivariate formal groups. Integer multiples of the
identity lie in its actual endomorphism ring, whose multiplication is composition.
A compositional inverse of an endomorphism preserves the same formal law: cancel the
original endomorphism from the formal group homomorphism identity.
-/

namespace MathlibExt.NumberTheory
open MvPowerSeries MvFormalGroup
noncomputable section
variable {R : Type*} [CommRing R]
private abbrev P (ι : Type*) := MvPowerSeries ι R
private abbrev V := Fin 1
private abbrev B := V ⊕ V
private def comp {σ τ υ : Type*} (a : τ → P (R := R) υ) (b : σ → P (R := R) τ) :=
  fun i ↦ (b i).subst a
private lemma assoc {σ τ υ κ : Type*} {a : κ → P (R := R) υ} {b : τ → P (R := R) κ}
    (c : σ → P (R := R) τ) (ha : HasSubst a) (hb : HasSubst b) :
    comp a (comp b c)=comp (comp a b) c := funext (fun i ↦ subst_comp_subst_apply hb ha (c i))
private def pair (a : V → P (R := R) V) : B → P (R := R) B :=
  Sum.elim (comp (X ∘ Sum.inl) a) (comp (X ∘ Sum.inr) a)
private lemma pairAdm {a : V → P (R := R) V}
    (ha : ∀ i, (a i).constantCoeff = 0) : HasSubst (pair a) := by
  apply hasSubst_of_constantCoeff_zero; rintro (i|i)
  all_goals apply constantCoeff_subst_eq_zero _ (fun _ ↦ constantCoeff_X _) (ha i)
  all_goals exact hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)
private lemma pairComp {a b : V → P (R := R) V} (ha : ∀ i, (a i).constantCoeff = 0)
    (_hb : HasSubst b) : comp (pair a) (pair b)=pair (comp a b) := by
  have side (j : V → B) (eq : ∀ i, pair a (j i) = (a i).subst (X ∘ j)) (i : V) :
      subst (pair a) ((b i).subst (X ∘ j : V → P (R := R) B)) =
        (comp a b i).subst (X ∘ j : V → P (R := R) B) := by
    have adm : HasSubst (X ∘ j : V → P (R := R) B) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
    rw [subst_comp_subst_apply adm (pairAdm ha)]; dsimp [comp]
    rw [subst_comp_subst_apply (hasSubst_of_constantCoeff_zero ha) adm]; congr 1
    funext l; rw [subst_X (pairAdm ha),eq]
  funext i; cases i with
  | inl i => exact side Sum.inl (fun _ ↦ rfl) i
  | inr i => exact side Sum.inr (fun _ ↦ rfl) i
private lemma pairX : pair (X : V → P (R := R) V)=X := by
  funext i; rcases i with i|i <;> apply subst_X <;>
    exact hasSubst_of_constantCoeff_zero (fun _ ↦ constantCoeff_X _)
private lemma inverseHom {F : MvFormalGroup 1 R} (u : End F)
    (v : V → P (R := R) V) (vz : ∀ i, (v i).constantCoeff = 0)
    (vu : comp v u.toPowerSeries = X) (uv : comp u.toPowerSeries v = X) : IsUnit u := by
  let f := u.toPowerSeries; let L := F.toPowerSeries
  have hF : comp L f=comp (pair f) L := funext u.subst_eq
  have hL : HasSubst L := F.hasSubst_toPowerSeries; have hf := u.hasSubst_toPowerSeries
  have hv := hasSubst_of_constantCoeff_zero vz
  have idl {ι τ : Type} (a : ι → P (R := R) τ) : comp X a=a :=
    funext (fun i ↦ congrFun subst_self _)
  have idr {ι τ : Type} {a : ι → P (R := R) τ} (h : HasSubst a) : comp a X=a := funext (subst_X h)
  have invlaw : comp L v=comp (pair v) L := by
    calc comp L v = comp X (comp L v) := (idl _).symm
         _ = comp (comp (pair v) (pair f)) (comp L v) := by rw [pairComp vz hf,vu,pairX]
         _ = comp (pair v) (comp (pair f) (comp L v)) :=
           (assoc _ (pairAdm vz) (pairAdm u.constantCoeff_eq_zero)).symm
         _ = comp (pair v) (comp (comp L f) v) := by
           rw [assoc v (pairAdm u.constantCoeff_eq_zero) hL,hF]
         _ = comp (pair v) L := by rw [← assoc v hL hf,uv,idr hL]
  let w : End F := ⟨v,vz,fun i ↦ congrFun invlaw i⟩
  exact ⟨⟨u,w,Hom.ext vu,Hom.ext uv⟩,rfl⟩

private abbrev e := finOneEquiv
private def univ (a : P (R := R) V) : PowerSeries R := rename e.toEmbedding a
private lemma cf (a : P (R := R) V) (n : ℕ) :
    (univ a).coeff n=a.coeff (Finsupp.single 0 n) := by
  have h := coeff_embDomain_rename e.toEmbedding a (Finsupp.single 0 n)
  rw [Finsupp.embDomain_single] at h; exact h
private lemma cv (a b : P (R := R) V) (az : a.constantCoeff = 0) :
    univ (b.subst (fun _ : V ↦ a)) = (univ b).subst (univ a) := by
  have hx : HasSubst (X ∘ e.toEmbedding : V → P (R := R) Unit) :=
      hasSubst_of_constantCoeff_zero fun _ ↦ constantCoeff_X _
  have ha : HasSubst (fun _ : V ↦ a) := hasSubst_of_constantCoeff_zero fun _ ↦ az
  have z : (univ a).constantCoeff=0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,cf]; simpa using az
  have h' := PowerSeries.HasSubst.of_constantCoeff_zero' z
  simp only [univ,rename_eq_subst,PowerSeries.subst_def]
  rw [subst_comp_subst_apply ha hx]
  have un : subst (X ∘ e.toEmbedding : V → P (R := R) Unit) a=univ a :=
    (rename_eq_subst e.toEmbedding a).symm
  simp only [un]
  rw [subst_comp_subst_apply hx h'.const]; congr 1
  funext i; simp [subst_X h'.const]

/-- **Signed integer multiplication is an automorphism of a formal group exactly for unit scalars.**
For a one-dimensional commutative formal group law over any commutative ring, integer
multiplication defines a formal endomorphism. Its linear coefficient is the integer in
the base ring, and it admits a two-sided inverse endomorphism precisely when that
coefficient is a unit.

Source: Andrew V. Sutherland, MIT 18.786 *Number Theory II*, Spring 2018, Lecture 32,
Example 32.8, p. 5, <https://math.mit.edu/classes/18.786/2018/LectureNotes32.pdf>.
This uses the dimension-one model of multivariate formal groups. The proof follows Lemma 32.5
(with Lemma 32.3) of the same lecture (not read; unverified), applied to `[n]_F`. -/
public theorem formal_integer_multiplication_automorphism (R : Type*) [CommRing R]
    (F : MvFormalGroup 1 R) [F.IsComm] (n : ℤ) :
    (((n : End F).toPowerSeries 0).coeff (Finsupp.single 0 1) = (n:R)) ∧
    (IsUnit (n : End F) ↔ IsUnit (n:R)) := by
  let u := (n : End F); let f := u.toPowerSeries 0
  have h := congrArg (fun M : Matrix (Fin 1) (Fin 1) R ↦ M 0 0) (linearPartHom_intCast F n)
  have coeff : f.coeff (Finsupp.single 0 1)=(n:R) := by
    change f.coeff (Finsupp.single 0 1)=(n • (1 : Matrix (Fin 1) (Fin 1) R)) 0 0 at h
    simpa [Matrix.smul_apply] using h
  refine ⟨coeff,?_,?_⟩
  · intro hu; have mat := hu.map (linearPartHom F)
    have det := mat.map (Matrix.detMonoidHom : Matrix (Fin 1) (Fin 1) R →* R)
    change IsUnit (linearPartHom F (n:End F)).det at det
    simpa [map_intCast,Matrix.det_fin_one,Matrix.intCast_apply] using det
  · intro unit
    let s := univ f
    have sn : IsUnit (s.coeff 1) := by
      rw [show s.coeff 1=f.coeff (Finsupp.single 0 1) from cf f 1,coeff]; exact unit
    have sz : s.constantCoeff=0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,cf]
      simpa [f] using u.constantCoeff_eq_zero 0
    let t := s.substInvOfIsUnit sn
    let g := (renameEquiv R e).symm t
    have inv (x : P (R := R) V) : univ x=renameEquiv R e x := rfl
    have gg : univ g=t := (renameEquiv R e).apply_symm_apply _
    have gz : g.constantCoeff=0 := by
      have H := congrArg (PowerSeries.coeff 0) gg; rw [cf] at H
      simpa [t] using H
    have same (i : V) : u.toPowerSeries i=f := congrArg u.toPowerSeries (Subsingleton.elim i 0)
    have X1 (i : V) : univ (X i : P (R := R) V)=PowerSeries.X := rename_X _ _
    apply inverseHom u (fun _ ↦ g) (fun _ ↦ gz)
    · funext i; apply (renameEquiv R e).injective; change univ (_)=univ _
      rw [show comp (fun _ ↦ g) u.toPowerSeries i=(u.toPowerSeries i).subst (fun _ ↦ g) from rfl,
        same,cv _ _ gz,gg,X1]
      exact s.subst_substInvOfIsUnit_right sz sn
    · funext i; apply (renameEquiv R e).injective; change univ (_)=univ _
      rw [show comp u.toPowerSeries (fun _ ↦ g) i=g.subst u.toPowerSeries from rfl,
        funext same,cv _ _ (u.constantCoeff_eq_zero 0),gg,X1]
      exact s.subst_substInvOfIsUnit_left sz sn

end
end MathlibExt.NumberTheory
