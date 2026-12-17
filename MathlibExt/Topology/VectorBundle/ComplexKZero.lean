/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.VectorBundle.FiniteComplexBundle
public import MathlibExt.Algebra.Category.Grp.GrothendieckAddGroup

/-! # The additive group of geometric complex vector bundles -/

@[expose] public section

open Function Set Topology

namespace ComplexTopologicalKTheory

universe u v

namespace BundleFamily

variable {X : Type u} [TopologicalSpace X]

-- The ordinary product topology on a constant family.
@[nolint docBlame] def trivial (X : Type u) [TopologicalSpace X] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] : BundleFamily X where
  fibre _ := ModuleCat.of ℂ F
  topology := TopologicalSpace.induced (fun p : Σ _ : X, F ↦ (p.1, p.2)) inferInstance
  continuous_proj := by
    let f (p : Σ _ : X, F) := (p.1, p.2)
    let _ := TopologicalSpace.induced f inferInstance
    have h : Continuous f := continuous_induced_dom
    exact continuous_fst.comp h

lemma continuous_trivial_iff {Y : Type v} [TopologicalSpace Y] {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : Y → (trivial X F).Total} :
    Continuous f ↔ Continuous (fun y ↦ (f y).1) ∧ Continuous (fun y ↦ (f y).2) :=
  (continuous_induced_rng (f := fun p : Σ _ : X, F ↦ (p.1, p.2)) (g := f)).trans
    continuous_prodMk

-- The trivial bundle is covered by a single chart on all of X.
@[nolint docBlame] def trivialChart (X : Type u) [TopologicalSpace X] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Module.Finite ℂ F] : Chart (trivial X F) where
  domain := univ
  isOpen_domain := isOpen_univ
  model := F
  finite := inferInstance
  linear _ := LinearEquiv.refl ℂ F
  openEmbedding := by
    let k (p : (trivial X F).Total) : X × F := (p.1, p.2)
    have hk : IsEmbedding k := by
      change @IsEmbedding _ _ (TopologicalSpace.induced (fun p : Σ _ : X, F ↦ (p.1, p.2)) _)
        _ (fun p : Σ _ : X, F ↦ (p.1, p.2))
      apply IsEmbedding.induced
      rintro ⟨x, a⟩ ⟨y, b⟩ h
      cases h
      rfl
    refine ⟨hk.of_comp_iff.mp (IsEmbedding.subtypeVal.prodMap IsEmbedding.id), ?_⟩
    rw [range_eq_univ.mpr]
    · exact isOpen_univ
    · exact fun p ↦ ⟨(⟨p.1, mem_univ _⟩, p.2), by cases p; rfl⟩

-- Products of isomorphisms are continuous in the fibre-product topology.
noncomputable def Iso.sumCongr {E E' F F' : BundleFamily X} (h : Iso E E') (k : Iso F F') :
    Iso (sum E F) (sum E' F') where
  linear x := (h.linear x).prodCongr (k.linear x)
  continuous_toFun := continuous_sum_iff.mpr
    ⟨h.continuous_toFun.comp (continuous_sum_fst E F),
      k.continuous_toFun.comp (continuous_sum_snd E F)⟩
  continuous_invFun := continuous_sum_iff.mpr
    ⟨h.continuous_invFun.comp (continuous_sum_fst E' F'),
      k.continuous_invFun.comp (continuous_sum_snd E' F')⟩

-- Continuity of swapping the two summands follows by swapping the projections.
lemma continuous_sum_swap (E F : BundleFamily X) :
    Continuous (fun p : (sum E F).Total ↦ (⟨p.1, (p.2.2, p.2.1)⟩ : (sum F E).Total)) :=
  continuous_sum_iff.mpr ⟨continuous_sum_snd E F, continuous_sum_fst E F⟩

noncomputable def sumComm (E F : BundleFamily X) : Iso (sum E F) (sum F E) where
  linear x := LinearEquiv.prodComm ℂ (E.fibre x) (F.fibre x)
  continuous_toFun := continuous_sum_swap E F
  continuous_invFun := continuous_sum_swap F E

-- Reassociation preserves all three projections.
noncomputable def sumAssoc (E F G : BundleFamily X) :
    Iso (sum (sum E F) G) (sum E (sum F G)) where
  linear x := LinearEquiv.prodAssoc ℂ (E.fibre x) (F.fibre x) (G.fibre x)
  continuous_toFun := by
    apply continuous_sum_iff.mpr
    constructor
    · exact (continuous_sum_fst E F).comp (continuous_sum_fst (sum E F) G)
    · apply continuous_sum_iff.mpr
      exact ⟨(continuous_sum_snd E F).comp (continuous_sum_fst (sum E F) G),
        continuous_sum_snd (sum E F) G⟩
  continuous_invFun := by
    apply continuous_sum_iff.mpr
    constructor
    · apply continuous_sum_iff.mpr
      exact ⟨continuous_sum_fst E (sum F G),
        (continuous_sum_fst F G).comp (continuous_sum_snd E (sum F G))⟩
    · exact (continuous_sum_snd F G).comp (continuous_sum_snd E (sum F G))

noncomputable def sumZero (E : BundleFamily X) : Iso (sum E (trivial X (Fin 0 → ℂ))) E where
  linear x := by
    change (E.fibre x × (Fin 0 → ℂ)) ≃ₗ[ℂ] E.fibre x
    exact LinearEquiv.prodUnique
  continuous_toFun := continuous_sum_fst _ _
  continuous_invFun := by
    apply continuous_sum_iff.mpr
    refine ⟨continuous_id, continuous_trivial_iff.mpr ⟨E.continuous_proj, ?_⟩⟩
    exact continuous_const

end BundleFamily

namespace FiniteComplexBundle

variable {X : Type u} [TopologicalSpace X]

-- On the overlap of two local domains the direct sum carries the product chart.
@[nolint docBlame] noncomputable def sum (E F : FiniteComplexBundle X) : FiniteComplexBundle X where
  toBundleFamily := E.toBundleFamily.sum F.toBundleFamily
  locally_trivial x := by
    obtain ⟨c, hc⟩ := E.locally_trivial x
    obtain ⟨d, hd⟩ := F.locally_trivial x
    exact ⟨c.sum d, hc, hd⟩

-- Trivial bundles have a single global model, but other bundles need not.
@[nolint docBlame] def trivial (X : Type u) [TopologicalSpace X] (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] [Module.Finite ℂ F] : FiniteComplexBundle X where
  toBundleFamily := BundleFamily.trivial X F
  locally_trivial _ := ⟨BundleFamily.trivialChart X F, mem_univ _⟩

lemma finite_fibre (E : FiniteComplexBundle X) (x : X) : Module.Finite ℂ (E.fibre x) := by
  obtain ⟨c, hx⟩ := E.locally_trivial x
  let _ : Module.Finite ℂ c.model := c.finite
  exact Module.Finite.of_surjective (c.linear ⟨x, hx⟩).toLinearMap (c.linear ⟨x, hx⟩).surjective

-- The varying rank is the finite dimension of the actual fibre.
@[nolint docBlame] noncomputable def rank (E : FiniteComplexBundle X) (x : X) : ℕ :=
  Module.finrank ℂ (E.fibre x)

theorem rank_locally_constant (E : FiniteComplexBundle X) (x : X) :
    ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, E.rank y = E.rank x := by
  obtain ⟨c, hc⟩ := E.locally_trivial x
  refine ⟨c.domain, c.isOpen_domain, hc, fun y hy ↦ ?_⟩
  exact (c.linear ⟨y, hy⟩).finrank_eq.symm.trans (c.linear ⟨x, hc⟩).finrank_eq

end FiniteComplexBundle

variable (X : Type u) [TopologicalSpace X]

-- Only geometric bundle isomorphisms identify representatives.
@[nolint docBlame] def bundleIsoSetoid : Setoid (FiniteComplexBundle X) where
  r E F := Nonempty (BundleFamily.Iso E.toBundleFamily F.toBundleFamily)
  iseqv := ⟨fun _ ↦ ⟨BundleFamily.Iso.refl _⟩, fun ⟨e⟩ ↦ ⟨e.symm⟩,
    fun ⟨e⟩ ⟨f⟩ ↦ ⟨e.trans f⟩⟩

-- The input monoid is the quotient by ordinary bundle isomorphism, not stable isomorphism.
@[nolint docBlame] def BundleClasses := Quotient (bundleIsoSetoid X)

variable {X}

@[nolint docBlame] def bundleClass (E : FiniteComplexBundle X) : BundleClasses X := Quotient.mk _ E

theorem bundleClass_eq_iff (E F : FiniteComplexBundle X) :
    bundleClass E = bundleClass F ↔ Nonempty (BundleFamily.Iso E.toBundleFamily F.toBundleFamily) :=
  Quotient.eq

noncomputable instance : Zero (BundleClasses X) :=
  ⟨bundleClass (FiniteComplexBundle.trivial X (Fin 0 → ℂ))⟩

noncomputable instance : Add (BundleClasses X) :=
  ⟨Quotient.map₂ FiniteComplexBundle.sum (fun _ _ ⟨e⟩ _ _ ⟨f⟩ ↦ ⟨e.sumCongr f⟩)⟩

noncomputable instance : AddCommMonoid (BundleClasses X) where
  add_zero a := by
    induction a using Quotient.inductionOn with | h E =>
    exact Quotient.sound ⟨E.toBundleFamily.sumZero⟩
  zero_add a := by
    induction a using Quotient.inductionOn with | h E =>
    exact Quotient.sound ⟨(BundleFamily.sumComm _ _).trans E.toBundleFamily.sumZero⟩
  add_comm a b := by
    induction a using Quotient.inductionOn with | h E =>
    induction b using Quotient.inductionOn with | h F =>
    exact Quotient.sound ⟨BundleFamily.sumComm E.toBundleFamily F.toBundleFamily⟩
  add_assoc a b c := by
    induction a using Quotient.inductionOn with | h E =>
    induction b using Quotient.inductionOn with | h F =>
    induction c using Quotient.inductionOn with | h G =>
    exact Quotient.sound ⟨BundleFamily.sumAssoc E.toBundleFamily F.toBundleFamily G.toBundleFamily⟩
  nsmul := nsmulRec

theorem bundleClass_sum (E F : FiniteComplexBundle X) :
    bundleClass (E.sum F) = bundleClass E + bundleClass F := rfl

/-- **Additive complex topological K-theory in degree zero.** For a topological space $X$, take
isomorphism classes of finite-rank complex vector bundles over $X$, with direct sum as addition
and the trivial rank-zero bundle as zero. The additive group $K^0(X)$ is this monoid's
Grothendieck group. The construction applies in particular to finite CW complexes.

Source: [A. Hatcher, *Vector Bundles and K-Theory* (v2.2, §2.1, pp. 39–40)][hatcher2017vbkt].
Hatcher assumes a compact Hausdorff base (p. 39); the group completion here is defined for any
base space. -/
abbrev ComplexKZero (X : Type u) [TopologicalSpace X] :=
  Algebra.GrothendieckAddGroup (BundleClasses X)

-- The virtual class of a genuine bundle.
@[nolint docBlame] noncomputable abbrev ofBundle (E : FiniteComplexBundle X) : ComplexKZero X :=
  Algebra.GrothendieckAddGroup.of (bundleClass E)

namespace FiniteComplexBundle

-- Pullback uses the old chart over the preimage of its open domain.
@[nolint docBlame] noncomputable def pullback {Y : Type v} [TopologicalSpace Y]
    (E : FiniteComplexBundle X) (f : C(Y, X)) : FiniteComplexBundle Y where
  toBundleFamily := E.toBundleFamily.pullback f
  locally_trivial y := by
    obtain ⟨c, hc⟩ := E.locally_trivial (f y)
    exact ⟨c.pullback f, hc⟩

end FiniteComplexBundle

namespace BundleFamily

-- Pullback commutes with direct sum by rearranging the same coordinates.
def pullbackSum {Y : Type v} [TopologicalSpace Y] (E F : BundleFamily X) (f : C(Y, X)) :
    Iso ((sum E F).pullback f) (sum (E.pullback f) (F.pullback f)) where
  linear _ := LinearEquiv.refl _ _
  continuous_toFun := by
    have h := continuous_pullback_iff.mp (continuous_id : Continuous (id :
      ((sum E F).pullback f).Total → ((sum E F).pullback f).Total))
    exact continuous_sum_iff.mpr
      ⟨continuous_pullback_iff.mpr ⟨h.1, (continuous_sum_fst E F).comp h.2⟩,
        continuous_pullback_iff.mpr ⟨h.1, (continuous_sum_snd E F).comp h.2⟩⟩
  continuous_invFun := by
    have he := continuous_pullback_iff.mp (continuous_sum_fst (E.pullback f) (F.pullback f))
    have hf := continuous_pullback_iff.mp (continuous_sum_snd (E.pullback f) (F.pullback f))
    exact continuous_pullback_iff.mpr ⟨he.1, continuous_sum_iff.mpr ⟨he.2, hf.2⟩⟩

-- The pullback of a trivial bundle is trivial, with the same linear fibres.
def pullbackTrivial {Y : Type v} [TopologicalSpace Y] (f : C(Y, X)) (F : Type)
    [NormedAddCommGroup F] [NormedSpace ℂ F] :
    Iso ((trivial X F).pullback f) (trivial Y F) where
  linear _ := LinearEquiv.refl _ _
  continuous_toFun := by
    have h := continuous_pullback_iff.mp (continuous_id : Continuous (id :
      ((trivial X F).pullback f).Total → ((trivial X F).pullback f).Total))
    exact continuous_trivial_iff.mpr ⟨h.1, (continuous_trivial_iff.mp h.2).2⟩
  continuous_invFun := by
    have h := continuous_trivial_iff.mp (continuous_id : Continuous (id :
      (trivial Y F).Total → (trivial Y F).Total))
    exact continuous_pullback_iff.mpr
      ⟨h.1, continuous_trivial_iff.mpr ⟨f.continuous.comp h.1, h.2⟩⟩

end BundleFamily

-- Ordinary geometric pullback on the direct-sum monoids.
@[nolint docBlame] noncomputable def pullbackClasses {Y : Type v} [TopologicalSpace Y]
    (f : C(Y, X)) : BundleClasses X →+ BundleClasses Y where
  toFun := Quotient.map (fun E : FiniteComplexBundle X ↦ E.pullback f)
    (fun _ _ ⟨h⟩ ↦ ⟨h.pullback f⟩)
  map_zero' := Quotient.sound ⟨BundleFamily.pullbackTrivial f (Fin 0 → ℂ)⟩
  map_add' := by
    intro a b
    induction a using Quotient.inductionOn with | h E =>
    induction b using Quotient.inductionOn with | h F =>
    exact Quotient.sound ⟨BundleFamily.pullbackSum E.toBundleFamily F.toBundleFamily f⟩

/-- **Pullback in additive complex K-theory.** A continuous map $f:Y\to X$ induces an additive
homomorphism $K^0(X)\to K^0(Y)$ by pulling back the vector bundles in a virtual difference.

Source: [A. Hatcher, *Vector Bundles and K-Theory* (v2.2, §2.1, p. 40)][hatcher2017vbkt]. -/
noncomputable def pullbackKZero {Y : Type v} [TopologicalSpace Y] (f : C(Y, X)) :
    ComplexKZero X →+ ComplexKZero Y :=
  Algebra.GrothendieckAddGroup.lift (Algebra.GrothendieckAddGroup.of.comp (pullbackClasses f))

@[simp] theorem pullbackKZero_ofBundle {Y : Type v} [TopologicalSpace Y] (f : C(Y, X))
    (E : FiniteComplexBundle X) : pullbackKZero f (ofBundle E) = ofBundle (E.pullback f) :=
  Algebra.GrothendieckAddGroup.lift_of _ _

/-- **Basepoint restriction in additive complex K-theory.** For a pointed space $(X,x_0)$,
the map $K^0(X)\to K^0(*)$ sends a virtual difference to the difference of its fibres over $x_0$.

Source: [A. Hatcher, *Vector Bundles and K-Theory* (v2.2, §2.1, p. 40)][hatcher2017vbkt]. -/
noncomputable def restrictBasepoint (x₀ : X) : ComplexKZero X →+ ComplexKZero PUnit.{1} :=
  pullbackKZero (ContinuousMap.const PUnit.{1} x₀)

/-- **Reduced additive complex K-theory in degree zero.** The reduced group of a pointed
space $(X,x_0)$ is the kernel of restriction $K^0(X)\to K^0(*)$ to the basepoint.

Source: [A. Hatcher, *Vector Bundles and K-Theory* (v2.2, §2.1, p. 40)][hatcher2017vbkt]. -/
noncomputable def ReducedKZero (x₀ : X) : AddSubgroup (ComplexKZero X) :=
  (restrictBasepoint x₀).ker

end ComplexTopologicalKTheory
