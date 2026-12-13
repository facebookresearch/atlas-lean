/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.PuncturedEquatorialFold
public import MathlibExt.AlgebraicTopology.SingularHomology.Local
public import MathlibExt.AlgebraicTopology.SingularHomology.ProjectiveHemisphereGroups
import Mathlib.Algebra.Homology.ShortComplex.Ab
import Mathlib.Tactic

/-! # The two summands of the homology of an equatorial antipodal quotient -/
noncomputable section
open CategoryTheory CategoryTheory.Limits Set Function Topology AlgebraicTopology Metric ZeroObject
open scoped LinearAlgebra.Projectivization
namespace EquatorialAntipodes
local notation "S" d => sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
local notation "P" d => ℙ ℝ (Fin (d + 1) → ℝ)
private abbrev H (k : ℕ) :=
  (singularHomologyFunctor.{0} AddCommGrpCat.{0} k).obj (AddCommGrpCat.of ℤ)
private abbrev R (k : ℕ) :=
  relativeSingularHomologyFunctor.{0} AddCommGrpCat.{0} (AddCommGrpCat.of ℤ) k
private def src (d : ℕ) := TopPair.ofSubset (X := TopCat.of (S d)) ({southPt d}ᶜ : Set (S d))
private def tgt (d : ℕ) :=
  TopPair.ofSubset (X := TopCat.of (Space d)) ({project d (southPt d)}ᶜ : Set (Space d))
private def onPair (d : ℕ) : src d ⟶ tgt d :=
  puncturedPairMap (TopCat.ofHom (project d)) (southPt d)
  (fun z ↦ mt (south_fiber d z).mp)
private abbrev rel (k : ℕ) (p : TopPair.{0}) :=
  singularHomologyPairQuotientMap AddCommGrpCat (AddCommGrpCat.of ℤ) p k
private def lower (d) : Set (Space d) := {z | quotientHeight d z < 0}
-- On the open lower hemisphere the projection is an open embedding. Compare
-- the two local pairs via that shared neighborhood of the south pole.
private lemma localIso (d k : ℕ) : IsIso ((R k).map (onPair d)) := by
  let B := lower d; let A := project d ⁻¹' B
  have bo : IsOpen B := isOpen_lt (quotientHeight d).continuous continuous_const
  let i := TopCat.subspaceIncl (X := TopCat.of (S d)) A; let q := (project d).restrictPreimage B
  let f := i ≫ TopCat.ofHom (project d)
  have io : IsOpenEmbedding i := (bo.preimage (project d).continuous).isOpenEmbedding_subtypeVal
  have qo : IsHomeomorph q := isHomeomorph_iff_isQuotientMap_injective.mpr
    ⟨(quotient_map d).restrictPreimage_isOpen bo, by
      intro x y e; apply Subtype.ext
      have hx : height d x.val < 0 := (quotientHeight_project d x.val) ▸ x.2
      exact ((project_eq ..).mp (congrArg Subtype.val e)).resolve_right (fun h ↦ hx.ne h.1)⟩
  have fo : IsOpenEmbedding f := bo.isOpenEmbedding_subtypeVal.comp qo.isOpenEmbedding
  let s : A := ⟨southPt d, by
    change quotientHeight d (project d (southPt d)) < 0
    rw [quotientHeight_project, height_apply]; simp [southPt]⟩
  let u := puncturedPairMap i s (fun _ ↦ io.injective.ne)
  let v := puncturedPairMap f s (fun _ ↦ fo.injective.ne)
  have a : IsIso ((R k).map u) :=
    isIso_localSingularHomologyMap_of_isOpenEmbedding _ k i io s isClosed_singleton
  have b : IsIso ((R k).map v) :=
    isIso_localSingularHomologyMap_of_isOpenEmbedding _ k f fo s (south_closed d)
  have eq : u ≫ onPair d = v := by ext <;> rfl
  exact @IsIso.of_isIso_fac_left _ _ _ _ _ _ _ _ a b (((R k).map_comp u (onPair d)).symm.trans
    (congrArg (R k).map eq))
private lemma conn (d : ℕ) (hd : 0 < d) : PathConnectedSpace (S d) := by
  have : PathConnectedSpace (ULift.{0} (S d)) := pathConnectedSpace_sphere.{0} d hd.ne'
  exact (Homeomorph.ulift.{0}.surjective : Surjective (Homeomorph.ulift : ULift
    (S d) ≃ₜ S d)).pathConnectedSpace Homeomorph.ulift.continuous
private lemma sourceIso (d k : ℕ) (hd : 0 < d) (hk : 0 < k) : IsIso (rel k (src d)) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1) := ⟨by simp⟩
  have ct : ContractibleSpace (src d).snd := contractibleSpace_sphere_compl_singleton d (southPt d)
  have cp : PathConnectedSpace (src d).fst := conn d hd
  let seq := singularPairShortComplex_shortExact AddCommGrpCat (AddCommGrpCat.of ℤ) (src d)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have hi : IsZero ((H (j + 1)).obj (src d).snd) :=
    isZero_singularHomologyℤ_of_contractible _ (by omega) (src d).snd
  have low : Mono ((H j).map (src d).map) := by
    by_cases h : j = 0
    · subst j; have e : IsIso ((H 0).map (src d).map) :=
      TopCat.isIso_singularHomologyMap_zero_of_pathConnected _ (AddCommGrpCat.of ℤ)
      infer_instance
    · exact (isZero_singularHomologyℤ_of_contractible _ h (src d).snd).mono _
  have : Mono (rel (j + 1) (src d)) := (seq.homology_exact₂ (j + 1)).mono_g (hi.eq_of_src _ _)
  have z := (seq.homology_exact₁ (j + 1) j rfl).mono_g_iff.mp low
  have : Epi (rel (j + 1) (src d)) := (seq.homology_exact₃ (j + 1) j rfl).epi_f z
  exact isIso_of_mono_of_epi _
private lemma markedMapIso (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    IsIso ((H k).map (TopCat.ofHom (project d)) ≫ rel k (tgt d)) := by
  have w :=
    singularHomologyPairQuotientMap_naturality AddCommGrpCat (AddCommGrpCat.of ℤ) k (onPair d)
  exact w ▸ IsIso.comp_isIso' (sourceIso d k hd hk) (localIso d k)
private lemma upperIso (n k : ℕ) : IsIso ((H k).map (TopCat.ofHom (puncturedHemisphere
    (n + 1)))) := by
  obtain ⟨r, l, ⟨h⟩⟩ := punctured_retract n
  have eq : r.comp (puncturedHemisphere (n + 1)) = ContinuousMap.id _ :=
    ContinuousMap.ext (fun a ↦ l a)
  exact (singularHomologyℤMapIso k (TopCat.ofHom (puncturedHemisphere (n + 1))) (TopCat.ofHom r)
    ((ContinuousMap.Homotopy.refl
      (ContinuousMap.id _)).cast eq.symm rfl) h.toHomotopy.symm).isIso_hom
-- Exactness gives the hemisphere summand, and the sphere supplies a section
-- of the passage to relative homology, up to the marked local isomorphism.
private def splitSum {A B X L : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup X]
    [AddCommGroup L]
    (i : A →+ X) (g : B →+ X) (p : X →+ L) (hi : Injective i) (ex : Function.Exact i p)
    (hp : Bijective (p.comp g)) : (A × B) ≃+ X := by
  let f := (i.comp (AddMonoidHom.fst A B)) + (g.comp (AddMonoidHom.snd A B))
  apply AddEquiv.ofBijective f; constructor
  · rintro ⟨a, b⟩ ⟨c, d⟩ h; change i a + g b = i c + g d at h
    have zero (z) : p (i z) = 0 := (ex (i z)).mpr ⟨z, rfl⟩
    have e := congrArg p h; rw [map_add, map_add, zero, zero, zero_add, zero_add] at e
    obtain rfl : b = d := hp.1 e; exact Prod.ext (hi (add_right_cancel h)) rfl
  · intro x; obtain ⟨b, hb⟩ := hp.2 (p x)
    have z : p (x-g b) = 0 := by rw [map_sub, ← show p (g b) = p x from hb, sub_self]
    obtain ⟨a, ha⟩ := (ex _).mp z; refine ⟨(a, b), ?_⟩
    change i a + g b = _; rw [ha, sub_add_cancel]

/-- **The projective hemisphere and the original sphere split positive homology.**
For a positive-dimensional sphere with antipodes identified only on its equator, the sum
of the maps on positive integral singular homology from the upper projective hemisphere
and from the original sphere is an isomorphism.

Source: Derived for the quotients posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online
edition, §2.2, Exercise 10, p. 156. -/
public theorem marked_split (d k : ℕ) (hd : 0 < d) (hk : 0 < k) :
    ∃ e : (singularHomologyℤ k (TopCat.of (P d)) × singularHomologyℤ k (TopCat.of (S d))) ≃+
        singularHomologyℤ k (TopCat.of (Space d)), ∀ a b,
      e (a, b) = ((singularHomologyℤFunctor k).map (TopCat.ofHom (hemisphere d))) a +
        ((singularHomologyℤFunctor k).map (TopCat.ofHom (project d))) b := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'; let d := n + 1
  let f := (H k).map (TopCat.ofHom (hemisphere d)); let g := (H k).map (TopCat.ofHom (project d))
  let h := (H k).map (TopCat.ofHom (puncturedHemisphere d)); let inc := (H k).map (tgt d).map
  let p := rel k (tgt d); let b := (H k).map (TopCat.ofHom (forgetSide d))
  have eq : f ≫ b = 𝟙 _ := by
    have e : TopCat.ofHom (hemisphere d) ≫ TopCat.ofHom (forgetSide d) = 𝟙 _ := by
      apply TopCat.hom_ext; ext1 z; exact (projective_hemisphere d).2.1 z
    exact ((H k).map_comp _ _).symm.trans ((congrArg (H k).map e).trans ((H k).map_id _))
  have inj : Injective f.hom :=
    (show LeftInverse b f from fun x ↦ ConcreteCategory.congr_hom eq x).injective
  have eq' : h ≫ inc = f := by
    have e : TopCat.ofHom (puncturedHemisphere d) ≫ (tgt d).map = TopCat.ofHom (hemisphere d) := by
      apply TopCat.hom_ext; ext1 z; exact puncturedHemisphere_val ..
    exact ((H k).map_comp _ _).symm.trans (congrArg (H k).map e)
  have hu : IsIso h := upperIso n k
  have seq := singularPairShortComplex_shortExact AddCommGrpCat (AddCommGrpCat.of ℤ) (tgt d)
  have ex : Function.Exact inc p :=
    (ShortComplex.ab_exact_iff_function_exact _).mp (seq.homology_exact₂ k)
  have ex' : Function.Exact f.hom p.hom := by
    intro x; rw [show p.hom x = 0 ↔ x ∈ range inc from ex x]; constructor
    · rintro ⟨z, rfl⟩; obtain ⟨a, rfl⟩ := (ConcreteCategory.bijective_of_isIso h).surjective z
      exact ⟨a, (ConcreteCategory.congr_hom eq' a).symm⟩
    · rintro ⟨a, rfl⟩; exact ⟨h a, ConcreteCategory.congr_hom eq' a⟩
  have iso : IsIso (g ≫ p) := markedMapIso d k hd hk
  exact ⟨splitSum f.hom g.hom p.hom inj ex' (ConcreteCategory.bijective_of_isIso (g ≫ p)),
    fun _ _ ↦ rfl⟩

end EquatorialAntipodes
end
