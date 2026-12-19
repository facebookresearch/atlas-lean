/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.BilinearForm.SymplecticBasis
public import Mathlib.LinearAlgebra.BilinearForm.IsometryEquiv
public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.BilinearForm
import Mathlib.LinearAlgebra.Projection
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.Tactic.LinearCombination

/-!
# Symplectic involutions with prescribed fixed dimension

The fixed space of a symplectic involution in odd characteristic is nondegenerate. The inverse
construction fixes a given nondegenerate subspace and negates its orthogonal complement. The
count uses ordered symplectic bases adapted to this decomposition.
-/

namespace LinearMap.BilinForm.SymplecticInvolutions

open Module Submodule LinearMap

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
variable {B : LinearMap.BilinForm K V}

private abbrev Inv (B : LinearMap.BilinForm K V) := {g : B.IsometryEquiv B // Function.Involutive g}
private abbrev Plane (B : LinearMap.BilinForm K V) (r : ℕ) :=
  {W : Submodule K V // (B.restrict W).Nondegenerate ∧ finrank K W = 2 * r}
private noncomputable abbrev fixed (g : B.IsometryEquiv B) :=
  LinearMap.ker (g.toLinearEquiv.toLinearMap - LinearMap.id)

omit [FiniteDimensional K V] in
private theorem mem_fixed (g : B.IsometryEquiv B) (x : V) : x ∈ fixed g ↔ g x = x :=
  sub_eq_zero

omit [FiniteDimensional K V] in
private theorem eq_zero_of_eq_neg (h2 : (2 : K) ≠ 0) {x : V} (hx : x = -x) : x = 0 := by
  have hz : (2 : K) • x = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.mp hx
  exact (smul_eq_zero.mp hz).resolve_left h2

omit [FiniteDimensional K V] in
private theorem anti (ha : B.IsAlt) (hn : B.Nondegenerate) (g : Inv B) {v : V}
    (hv : v ∈ B.orthogonal (fixed g.val)) : g.val v = -v := by
  apply eq_neg_iff_add_eq_zero.mpr; apply hn.1; intro y
  have hy : g.val y + y ∈ fixed g.val := (mem_fixed ..).mpr (by rw [map_add, g.prop, add_comm])
  have he : B (g.val v) y = B v (g.val y) := by
    calc
      _ = B (g.val v) (g.val (g.val y)) := by rw [g.prop]
      _ = _ := g.val.map_app' ..
  have h := ha.isRefl _ _ (hv _ hy)
  simpa only [map_add, LinearMap.add_apply, he] using h

omit [FiniteDimensional K V] in
private theorem fixed_nd (h2 : (2 : K) ≠ 0) (ha : B.IsAlt) (hn : B.Nondegenerate) (g : Inv B) :
    (B.restrict (fixed g.val)).Nondegenerate := by
  apply B.nondegenerate_restrict_of_disjoint_orthogonal ha.isRefl
  rw [disjoint_iff_inf_le]; intro x hx
  exact eq_zero_of_eq_neg h2 (((mem_fixed _ x).mp hx.1).symm.trans (anti ha hn g hx.2))

omit [FiniteDimensional K V] in
private theorem sum_pair (ha : B.IsAlt) (W : Submodule K V) (u u' : W) (v v' : B.orthogonal W) :
    B ((u : V) + v) ((u' : V) + v') = B u u' + B v v' := by
  simp only [map_add, LinearMap.add_apply, v'.prop u u.prop, ha.isRefl _ _ (v.prop u' u'.prop),
    add_zero, zero_add]

private noncomputable def reflect (ha : B.IsAlt) (W : Submodule K V)
    (hw : (B.restrict W).Nondegenerate) : Inv B := by
  let e := W.prodEquivOfIsCompl (B.orthogonal W) (isCompl_orthogonal_of_restrict_nondegenerate
    ha.isRefl hw)
  let neg : B.orthogonal W ≃ₗ[K] B.orthogonal W := LinearEquiv.neg K
  let s := (LinearEquiv.refl K W).prodCongr neg
  let R := e.symm.trans (s.trans e)
  have he (u : W) (v : B.orthogonal W) : R (e (u, v)) = e (u,-v) := by simp [R, s, neg]
  have hiso : ∀ x y, B (R x) (R y) = B x y := by
    rintro x y; obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x; obtain ⟨⟨u', v'⟩, rfl⟩ := e.surjective y
    rw [he, he]
    change B ((u : V) + ((-v : B.orthogonal W) : V)) ((u' : V) + ((-v' : B.orthogonal W) : V)) = _
    rw [sum_pair ha, show e (u, v) = (u : V) + v from rfl, show e (u', v') = (u' : V) + v' from rfl,
      sum_pair ha]; simp
  let g : B.IsometryEquiv B := { R with map_app' := hiso }
  refine ⟨g, fun x => ?_⟩
  obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x; change R (R _) = _; rw [he, he, neg_neg]

private theorem reflect_on_sum (ha : B.IsAlt) {W : Submodule K V}
    (hw : (B.restrict W).Nondegenerate) (u : W) (v : B.orthogonal W) :
    (reflect ha W hw).val ((u : V) + v) = (u : V) - v := by
  let e := W.prodEquivOfIsCompl (B.orthogonal W) (isCompl_orthogonal_of_restrict_nondegenerate
    ha.isRefl hw)
  let neg : B.orthogonal W ≃ₗ[K] B.orthogonal W := LinearEquiv.neg K
  change e ((LinearEquiv.refl K W).prodCongr neg (e.symm (e (u, v)))) = _
  rw [e.symm_apply_apply]; simp [e, neg, sub_eq_add_neg]

private theorem reflect_fixed (h2 : (2 : K) ≠ 0) (ha : B.IsAlt) {W : Submodule K V}
    (hw : (B.restrict W).Nondegenerate) : fixed (reflect ha W hw).val = W := by
  let e := W.prodEquivOfIsCompl (B.orthogonal W) (isCompl_orthogonal_of_restrict_nondegenerate
    ha.isRefl hw)
  ext x; obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
  rw [mem_fixed]; change (reflect ha W hw).val ((u : V) + v) = (u : V) + v ↔ _
  rw [reflect_on_sum]; constructor
  · intro h
    rw [sub_eq_add_neg] at h
    have hv : (v : V) = -(v : V) := (add_left_cancel h).symm
    change (u : V) + v.val ∈ W; rw [eq_zero_of_eq_neg h2 hv, add_zero]; exact u.prop
  · intro h; have hv := ((W.add_mem_iff_right u.prop).mp h : (v : V) ∈ W)
    have hv0 : (v : V) = 0 := (Submodule.disjoint_def.mp
      (isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl hw).disjoint) _ hv v.prop
    simp [hv0]

private noncomputable def fixedEquiv (h2 : (2 : K) ≠ 0) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (r : ℕ) : {g : Inv B // finrank K (fixed g.val) = 2 * r} ≃ Plane B r where
  toFun g := ⟨fixed g.val.val, fixed_nd h2 ha hn g.val, g.prop⟩
  invFun W := ⟨reflect ha W.val W.prop.1, by rw [reflect_fixed h2]; exact W.prop.2⟩
  left_inv g := by
    apply Subtype.ext; apply Subtype.ext; apply DFunLike.ext; intro x
    let W := fixed g.val.val
    have hw := fixed_nd h2 ha hn g.val
    let e := W.prodEquivOfIsCompl (B.orthogonal W) (isCompl_orthogonal_of_restrict_nondegenerate
      ha.isRefl hw)
    obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
    change (reflect ha W hw).val ((u : V) + v) = g.val.val ((u : V) + v)
    rw [reflect_on_sum, map_add, (mem_fixed _ _).mp u.prop, anti ha hn g.val v.prop, sub_eq_add_neg]
  right_inv W := Subtype.ext (reflect_fixed h2 ha W.prop.1)

private abbrev X (K : Type*) (k : ℕ) := (Fin k ⊕ Fin k) → K
private noncomputable abbrev std (K : Type*) [Field K] (k : ℕ) : LinearMap.BilinForm K (X K k) :=
  standardSymplecticForm (Pi.basisFun K (Fin k ⊕ Fin k))

private theorem xdim (K : Type*) [Field K] (k : ℕ) : finrank K (X K k) = 2 * k := by
  simp [X, two_mul]

private noncomputable def modelIso (ha : B.IsAlt) (hn : B.Nondegenerate) {k : ℕ}
    (hd : finrank K V = 2 * k) : (std K k).IsometryEquiv B := by
  let b := (exists_isSymplecticBasis_of_finrank_eq ha hn hd).choose
  have hb : B.IsSymplecticBasis b := (exists_isSymplecticBasis_of_finrank_eq ha hn hd).choose_spec
  refine { b.equivFun.symm with map_app' := ?_ }
  have vals (x : X K k) (j) : b.repr (b.equivFun.symm x) j = x j :=
    congrFun (b.equivFun.apply_symm_apply x) j
  intro x y; change B (b.equivFun.symm x) (b.equivFun.symm y) = _
  rw [hb.apply_eq_sum ha, standardSymplecticForm_apply]; simp only [vals, Pi.basisFun_repr]

private theorem mat_mem {k : ℕ} (F : X K k →ₗ[K] X K k) :
    F.toMatrix' ∈ Matrix.symplecticGroup (Fin k) K ↔ (std K k).comp F F = std K k := by
  rw [SymplecticGroup.mem_iff',
    ← (LinearMap.BilinForm.toMatrix' (n := Fin k ⊕ Fin k)).injective.eq_iff,
    LinearMap.BilinForm.toMatrix'_comp]
  have he : (std K k).toMatrix' = -Matrix.J (Fin k) K := by
    rw [← LinearMap.BilinForm.toMatrix_basisFun]; exact toMatrix_standardSymplecticForm _
  rw [he]; simp

private noncomputable def modelGroup (K : Type*) [Field K] (k : ℕ) :
    Matrix.symplecticGroup (Fin k) K ≃ (std K k).IsometryEquiv (std K k) := by
  let f (g : (std K k).IsometryEquiv (std K k)) : Matrix.symplecticGroup (Fin k) K :=
    ⟨g.toLinearEquiv.toLinearMap.toMatrix', (mat_mem _).mpr (by
      apply LinearMap.ext; intro x; apply LinearMap.ext; exact g.map_app' x)⟩
  apply Equiv.symm (Equiv.ofBijective f _)
  constructor
  · intro g h eq; apply DFunLike.ext; intro x
    exact LinearMap.congr_fun (LinearMap.toMatrix'.injective (congrArg Subtype.val eq)) x
  · intro M
    let e := M.val.toLinearEquiv'
      (M.val.invertibleOfIsUnitDet (SymplecticGroup.symplectic_det M.prop))
    have hm : (std K k).comp M.val.toLin' M.val.toLin' = std K k := (mat_mem _).mp (by simp)
    refine ⟨{ e with map_app' := fun x y => LinearMap.congr_fun (LinearMap.congr_fun hm x) y }, ?_⟩
    exact Subtype.ext (LinearMap.toMatrix'_toLin' M.val)

variable {P Q Z : Type*} [AddCommGroup P] [Module K P] [AddCommGroup Q] [Module K Q]
    [AddCommGroup Z] [Module K Z]

private def isoTorsor {A : LinearMap.BilinForm K P} {C : LinearMap.BilinForm K Q}
    (e : A.IsometryEquiv C) : A.IsometryEquiv A ≃ A.IsometryEquiv C where
  toFun f := f.trans e
  invFun f := f.trans e.symm
  left_inv f := DFunLike.ext _ _ fun x => e.toLinearEquiv.symm_apply_apply (f x)
  right_inv f := DFunLike.ext _ _ fun x => e.toLinearEquiv.apply_symm_apply (f x)

private def twoForm (A : LinearMap.BilinForm K P) (C : LinearMap.BilinForm K Q) :
    LinearMap.BilinForm K (P × Q) := A.comp (fst K P Q) (fst K P Q) + C.comp (snd K P Q) (snd K P Q)

private theorem two_nd {A : LinearMap.BilinForm K P} {C : LinearMap.BilinForm K Q}
    (ha : A.IsAlt) (hc : C.IsAlt) (hna : A.Nondegenerate) (hnc : C.Nondegenerate) :
    (twoForm A C).IsAlt ∧ (twoForm A C).Nondegenerate := by
  have alt : (twoForm A C).IsAlt := by
    intro x; change A x.1 x.1 + C x.2 x.2 = 0; rw [ha.self_eq_zero, hc.self_eq_zero, add_zero]
  refine ⟨alt, (LinearMap.IsRefl.nondegenerate_iff_separatingLeft alt.isRefl).mpr ?_⟩
  rintro ⟨x, y⟩ h; apply Prod.ext
  · apply hna.1; intro z; simpa [twoForm] using h (z, 0)
  · apply hnc.1; intro z; simpa [twoForm] using h (0, z)

private abbrev SumIso (B : LinearMap.BilinForm K V) (r s : ℕ) :=
  (twoForm (std K r) (std K s)).IsometryEquiv B
private abbrev Adapted (B : LinearMap.BilinForm K V) (r s : ℕ) :=
  Σ W : Plane B r, (std K r).IsometryEquiv (B.restrict W.val) ×
    (std K s).IsometryEquiv (B.restrict (B.orthogonal W.val))

private noncomputable def glue (ha : B.IsAlt) {r s : ℕ} (z : Adapted B r s) : SumIso B r s := by
  let W := z.1.val
  let e := W.prodEquivOfIsCompl (B.orthogonal W)
    (isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl z.1.prop.1)
  let f := z.2.1
  let g := z.2.2
  let G := (f.toLinearEquiv.prodCongr g.toLinearEquiv).trans e
  refine { G with map_app' := ?_ }
  rintro ⟨u, v⟩ ⟨u', v'⟩
  change B ((f u : V) + (g v : V)) ((f u' : V) + (g v' : V)) = _
  rw [sum_pair ha W]; exact congrArg₂ (· + ·) (f.map_app' u u') (g.map_app' v v')

private theorem glue_eval (ha : B.IsAlt) {r s : ℕ} (z : Adapted B r s) (x : X K r) (y : X K s) :
    glue ha z (x, y) = (z.2.1 x : V) + (z.2.2 y : V) := rfl

private theorem left_image (ha : B.IsAlt) {r s : ℕ} (z : Adapted B r s) :
    ((glue ha z).toLinearEquiv.toLinearMap ∘ₗ LinearMap.inl K (X K r) (X K s)).range = z.1.val := by
  ext x; constructor
  · rintro ⟨u, rfl⟩; change glue ha z (u, 0) ∈ _; simp [glue_eval]
  · intro h; obtain ⟨v, hv⟩ := z.2.1.surjective ⟨x, h⟩
    exact ⟨v, by change glue ha z (v, 0) = x; simpa [glue_eval] using congrArg Subtype.val hv⟩

private theorem glue_inj (ha : B.IsAlt) {r s : ℕ} :
    Function.Injective (glue ha (r := r) (s := s)) := by
  rintro ⟨W, f, g⟩ ⟨W', f', g'⟩ h
  have he : W = W' := Subtype.ext (by rw [← left_image ha ⟨W,(f, g)⟩, h, left_image])
  subst W'; congr 2
  · apply DFunLike.ext; intro x; apply Subtype.ext
    have e := DFunLike.congr_fun h (x, 0); simpa [glue_eval] using e
  · apply DFunLike.ext; intro y; apply Subtype.ext
    have e := DFunLike.congr_fun h (0, y); simpa [glue_eval] using e

private theorem glue_onto (ha : B.IsAlt) (hn : B.Nondegenerate) {r s : ℕ}
    (hd : finrank K V = 2 * (r + s)) : Function.Surjective (glue ha (r := r) (s := s)) := by
  intro e
  let A := std K r
  let C := std K s
  let f := e.toLinearEquiv.toLinearMap ∘ₗ LinearMap.inl K (X K r) (X K s)
  let g := e.toLinearEquiv.toLinearMap ∘ₗ LinearMap.inr K (X K r) (X K s)
  have fi : Function.Injective f := e.injective.comp LinearMap.inl_injective
  have gi : Function.Injective g := e.injective.comp LinearMap.inr_injective
  have hf (x y : X K r) : B (f x) (f y) = A x y := by
    simpa [twoForm, f] using e.map_app' (x, 0) (y, 0)
  have hg (x y : X K s) : B (g x) (g y) = C x y := by
    simpa [twoForm, g] using e.map_app' (0, x) (0, y)
  have cross (x : X K r) (y : X K s) : B (f x) (g y) = 0 := by
    simpa [twoForm, f, g] using e.map_app' (x, 0) (0, y)
  let W := f.range
  let F := LinearEquiv.ofInjective f fi
  have hW : finrank K W = 2 * r := (LinearMap.finrank_range_of_inj fi).trans (xdim K r)
  have hnd : (B.restrict W).Nondegenerate := by
    have alt : (B.restrict W).IsAlt := fun x => ha x.val
    apply (LinearMap.IsRefl.nondegenerate_iff_separatingLeft alt.isRefl).mpr
    intro z hz; obtain ⟨x, rfl⟩ := F.surjective z
    have nd : A.Nondegenerate := nondegenerate_standardSymplecticForm _
    have hx := nd.1 x (fun y => (hf x y).symm.trans (hz (F y)))
    rw [hx, map_zero]
  have he : g.range = B.orthogonal W := Submodule.eq_of_le_of_finrank_eq (by
    rintro _ ⟨y, rfl⟩ _ ⟨x, rfl⟩; exact cross x y) (by
    rw [LinearMap.finrank_range_of_inj gi, xdim, finrank_orthogonal hn, hW, hd]; omega)
  let G := (LinearEquiv.ofInjective g gi).trans (LinearEquiv.ofEq _ _ he)
  let z : Adapted B r s := ⟨⟨W, hnd, hW⟩, { F with map_app' := hf }, { G with map_app' := hg }⟩
  refine ⟨z, DFunLike.ext _ _ ?_⟩
  rintro ⟨x, y⟩; change f x + g y = e (x, y)
  exact (map_add e (x, 0) (0, y)).symm.trans (by simp)

private noncomputable def precomp {A : LinearMap.BilinForm K P} {C : LinearMap.BilinForm K Q}
    {D : LinearMap.BilinForm K Z} (e : A.IsometryEquiv C) :
    C.IsometryEquiv D ≃ A.IsometryEquiv D where
  toFun f := e.trans f
  invFun f := e.symm.trans f
  left_inv f := DFunLike.ext _ _ fun x => congrArg f (e.toLinearEquiv.apply_symm_apply x)
  right_inv f := DFunLike.ext _ _ fun x => congrArg f (e.toLinearEquiv.symm_apply_apply x)

local instance {A : LinearMap.BilinForm K P} {C : LinearMap.BilinForm K Q} [Finite P] [Finite Q] :
    Finite (A.IsometryEquiv C) := Finite.of_injective (fun g : A.IsometryEquiv C => (g : P → Q))
      DFunLike.coe_injective

private theorem plane_count [Finite K] (ha : B.IsAlt) (hn : B.Nondegenerate) {r s n : ℕ}
    (hd : finrank K V = 2 * n) (hrs : r + s = n) :
    Nat.card (Plane B r) * (Nat.card (Matrix.symplecticGroup (Fin r) K) *
      Nat.card (Matrix.symplecticGroup (Fin s) K)) =
        Nat.card (Matrix.symplecticGroup (Fin n) K) := by
  classical
  let _ : Finite V := Module.finite_of_finite K
  let _ := Fintype.ofFinite (Plane B r)
  let A := std K r
  let C := std K s
  have hsum := two_nd (A := A) (C := C) (isAlt_standardSymplecticForm _)
    (isAlt_standardSymplecticForm _) (nondegenerate_standardSymplecticForm _)
    (nondegenerate_standardSymplecticForm _)
  have dimsum : finrank K (X K r × X K s) = 2 * n := by rw [finrank_prod, xdim, xdim]; omega
  let e := modelIso hsum.1 hsum.2 dimsum
  let f := modelIso ha hn hd
  have fiber (W : Plane B r) :
      Nat.card ((A.IsometryEquiv (B.restrict W.val)) ×
        C.IsometryEquiv (B.restrict (B.orthogonal W.val))) =
      Nat.card (Matrix.symplecticGroup (Fin r) K) *
        Nat.card (Matrix.symplecticGroup (Fin s) K) := by
    let P := W.val
    let Q := B.orthogonal P
    have hr : finrank K P = 2 * r := W.prop.2
    have hs : finrank K Q = 2 * s := by rw [finrank_orthogonal hn, hd, hr]; omega
    have hc := isCompl_orthogonal_of_restrict_nondegenerate ha.isRefl W.prop.1
    have hc' : Disjoint Q (B.orthogonal Q) := by
      dsimp [Q]; rw [orthogonal_orthogonal hn ha.isRefl]; exact hc.disjoint.symm
    have hnQ := B.nondegenerate_restrict_of_disjoint_orthogonal ha.isRefl hc'
    let u := modelIso (B := B.restrict P) (fun x => ha x.val) W.prop.1 hr
    let v := modelIso (B := B.restrict Q) (fun x => ha x.val) hnQ hs
    exact (Nat.card_prod ..).trans (congrArg₂ (· * ·)
      (Nat.card_congr ((modelGroup K r).trans (isoTorsor u)).symm)
      (Nat.card_congr ((modelGroup K s).trans (isoTorsor v)).symm))
  have hglue := Equiv.ofBijective (glue ha (r := r) (s := s))
    ⟨glue_inj ha, glue_onto ha hn (hrs ▸ hd)⟩
  calc
    _ = Nat.card (Adapted B r s) := by
      rw [Nat.card_sigma, Nat.card_eq_fintype_card (α := Plane B r)]
      exact (Finset.sum_const_nat (s := Finset.univ) (fun W _ => fiber W)).symm
    _ = Nat.card (SumIso B r s) := Nat.card_congr hglue
    _ = Nat.card (Matrix.symplecticGroup (Fin n) K) :=
      Nat.card_congr ((precomp (D := B) e).trans (((modelGroup K n).trans (isoTorsor f)).symm))

private abbrev flat (B : LinearMap.BilinForm K V) (r : ℕ) := {g : B.IsometryEquiv B //
  Function.Involutive g ∧ finrank K (fixed g) = 2 * r}

private noncomputable def unpack (B : LinearMap.BilinForm K V) (r : ℕ) :
    flat B r ≃ {g : Inv B // finrank K (fixed g.val) = 2 * r} where
  toFun g := ⟨⟨g.val, g.prop.1⟩, g.prop.2⟩
  invFun g := ⟨g.val.val, g.val.prop, g.prop⟩
  left_inv _ := rfl
  right_inv _ := rfl

end LinearMap.BilinForm.SymplecticInvolutions

namespace LinearMap.BilinForm

open Module SymplecticInvolutions

/-- **Fixed spaces of symplectic involutions.** Let $V$ be a finite-dimensional vector space
with a nondegenerate alternating form over a field of characteristic different from two. The
fixed-space map gives a bijection from symplectic transformations squaring to the identity and
having fixed dimension $2r$ to nondegenerate $2r$-dimensional subspaces.

Source: J. Fulman, R. Guralnick and D. Stanton, *Asymptotics of the number of involutions in
finite classical groups*, Journal of Group Theory 20 (2017), no. 5, 871–902,
[DOI](https://doi.org/10.1515/jgth-2017-0011), read in
[arXiv:1602.03611v2](https://arxiv.org/pdf/1602.03611v2#page=17), §4, Lemma 4.1 and proof,
p. 17. For odd finite fields the proof identifies the two eigenspaces as orthogonal complements
and counts the conjugacy class at each fixed dimension. The bijection over arbitrary fields of
characteristic different from two is proved here. -/
public theorem exists_equiv_symplectic_involutions_fixedSpace {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] (B : LinearMap.BilinForm K V)
    (ha : B.IsAlt) (hn : B.Nondegenerate) (h2 : (2 : K) ≠ 0) (r : ℕ) :
    ∃ e : {g : B.IsometryEquiv B // Function.Involutive g ∧
        finrank K (LinearMap.ker (g.toLinearEquiv.toLinearMap - LinearMap.id)) = 2 * r} ≃
      {W : Submodule K V // (B.restrict W).Nondegenerate ∧ finrank K W = 2 * r},
      ∀ g, (e g).val = LinearMap.ker (g.val.toLinearEquiv.toLinearMap - LinearMap.id) :=
  ⟨(unpack B r).trans (fixedEquiv h2 ha hn r), fun _ => rfl⟩

end LinearMap.BilinForm

namespace Matrix

open Module LinearMap.BilinForm LinearMap.BilinForm.SymplecticInvolutions

/-- **Symplectic involutions of given fixed dimension.** In $\operatorname{Sp}(2n,q)$ over a
finite field of odd order $q$, the number of elements whose square is the identity and whose
fixed space has dimension $2r$, for $0\le r\le n$, is

$$\frac{|\operatorname{Sp}(2n,q)|}{|\operatorname{Sp}(2r,q)|\,|\operatorname{Sp}(2(n-r),q)|}.$$

The count includes $-I$ for $r=0$ and $I$ for $r=n$. When $n=0$ they coincide.

Source: J. Fulman, R. Guralnick and D. Stanton, *Asymptotics of the number of involutions in
finite classical groups*, Journal of Group Theory 20 (2017), no. 5, 871–902,
[DOI](https://doi.org/10.1515/jgth-2017-0011), read in
[arXiv:1602.03611v2](https://arxiv.org/pdf/1602.03611v2#page=17), §4, Lemma 4.1 and proof,
p. 17. The proof gives the class size for each value of the fixed dimension $2r$; the lemma
sums those sizes. -/
public theorem natCard_symplectic_involution_fixedDimension (K : Type*) [Field K] [Finite K]
    (h2 : (2 : K) ≠ 0) (n r : ℕ) (hr : r ≤ n) :
    Nat.card {g : symplecticGroup (Fin n) K // g ^ 2 = 1 ∧
      finrank K (LinearMap.ker (toLin' g.val - LinearMap.id)) = 2 * r} =
        Nat.card (symplecticGroup (Fin n) K) /
          (Nat.card (symplecticGroup (Fin r) K) * Nat.card (symplecticGroup (Fin (n - r)) K)) := by
  classical
  let B := std K n
  let ha : B.IsAlt := isAlt_standardSymplecticForm _
  let hn : B.Nondegenerate := nondegenerate_standardSymplecticForm _
  let e := (modelGroup K n).symm
  have matrix_def (g : B.IsometryEquiv B) : (e g).val = g.toLinearEquiv.toLinearMap.toMatrix' := rfl
  have hP (g : B.IsometryEquiv B) : Function.Involutive g ↔ (e g) ^ 2 = 1 := by
    rw [pow_two, Subtype.ext_iff]; change _ ↔ (e g).val * (e g).val = 1
    rw [matrix_def, ← Matrix.toLin'.injective.eq_iff, Matrix.toLin'_mul, Matrix.toLin'_one,
      Matrix.toLin'_toMatrix']
    exact ⟨fun h => LinearMap.ext h, fun h => LinearMap.congr_fun h⟩
  let f := e.subtypeEquiv
    (p := fun g : B.IsometryEquiv B => Function.Involutive g ∧ finrank K (fixed g) = 2 * r)
    (q := fun M : symplecticGroup (Fin n) K => M ^ 2 = 1 ∧
      finrank K (LinearMap.ker (toLin' M.val - LinearMap.id)) = 2 * r)
    (fun g => by rw [hP, matrix_def, Matrix.toLin'_toMatrix'])
  let u := (f.symm.trans (unpack B r)).trans (fixedEquiv h2 ha hn r)
  have count := plane_count ha hn (xdim K n) (show r + (n - r) = n by omega)
  rw [Nat.card_congr u, ← count, Nat.mul_div_cancel]
  exact Nat.mul_pos Nat.card_pos Nat.card_pos

end Matrix
