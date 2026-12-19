/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.DiskFamilyExcision
public import MathlibExt.AlgebraicTopology.SingularHomology.RelativeHomologyCoproducts
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExcision
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerExactness
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerHomotopy
public import MathlibExt.Topology.Category.TopPair.CoproductColimits
import Mathlib.Tactic

/-! # The characteristic disk classes form the relative homology coordinates -/

public noncomputable section
open Set Metric Topology Function CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace DiskFamily.Glued
local notation "V" => EuclideanSpace ℝ (Fin 2)
local notation "S" => sphere (0 : V) 1
local notation "D" => closedBall (0 : V) 1
variable {J Y : Type} [TopologicalSpace Y] (f : J → C(S, Y))

private def separate (J : Type) (j : J) : C(S, Σ _ : J, S) :=
  ⟨fun z ↦ ⟨j, z⟩, continuous_sigmaMk (σ := fun _ : J ↦ S)⟩

private def unglued : (Σ _ : J, D) ≃ₜ Glued (separate J) := by
  let v : C((Σ _ : J, S), Σ _ : J, D) := ⟨fun z ↦ ⟨z.1, boundary z.2⟩,
    continuous_sigma fun _ ↦ continuous_sigmaMk.comp (continuous_subtype_val.subtype_mk _)⟩
  let b (j : J) : C(D, Σ _ : J, D) := ⟨fun z ↦ ⟨j, z⟩, continuous_sigmaMk (σ := fun _ : J ↦ D)⟩
  let d := desc (separate J) v b (fun _ _ ↦ rfl)
  refine { toFun := fun z ↦ param (separate J) z.1 z.2, invFun := d,
           continuous_toFun := continuous_sigma (continuous_param _),
           continuous_invFun := d.continuous,
           left_inv := ?_, right_inv := ?_ }
  · rintro ⟨j, z⟩; exact desc_param ..
  · intro z; rcases reps (separate J) z with ⟨⟨j, u⟩, rfl⟩ | ⟨j, u, rfl⟩
    · have eq : d (base ⟨j, u⟩) = (⟨j, boundary u⟩ : Σ _ : J, D) := desc_base ..
      exact (congrArg (fun v : Σ _ : J, D ↦ param (separate J) v.1 v.2) eq).trans
        (param_boundary _ j u)
    · have eq : d (param (separate J) j u) = (⟨j, u⟩ : Σ _ : J, D) := desc_param ..
      exact congrArg (fun v : Σ _ : J, D ↦ param (separate J) v.1 v.2) eq

private def fold : C((Σ _ : J, S), Y) :=
  ⟨fun z ↦ f z.1 z.2, continuous_sigma fun j ↦ (f j).continuous⟩

@[expose]
def diskPair : TopPair := TopPair.of (TopCat.ofHom (X := TopCat.of S) (Y := TopCat.of D)
  ⟨boundary, continuous_subtype_val.subtype_mk _⟩) (IsEmbedding.subtypeVal.of_comp
    (continuous_subtype_val.subtype_mk _)
    (continuous_subtype_val : Continuous (Subtype.val : D → V)))

@[expose]
def characteristic (j : J) : diskPair ⟶ pair f := TopPair.ofHom
  (TopCat.ofHom ⟨param f j, continuous_param f j⟩) (TopCat.ofHom (f j))
  (by ext z; exact (param_boundary f j z).symm)


private def separatePairIso : TopPair.sigma (fun _ : J ↦ diskPair) ≅ pair (separate J) := by
  let e := TopCat.sigmaIsoSigma fun _ : J ↦ TopCat.of S
  let k : (∐ fun _ : J ↦ TopCat.of D) ≅ TopCat.of (Glued (separate J)) :=
    (TopCat.sigmaIsoSigma fun _ : J ↦ TopCat.of D) ≪≫ TopCat.isoOfHomeo (unglued (J := J))
  refine CategoryTheory.MorphismProperty.Arrow.isoMk e k ?_
  apply Sigma.hom_ext; intro j
  apply TopCat.ext; intro z
  have hι := ConcreteCategory.congr_hom (Sigma.ι_map (fun _ : J ↦ diskPair.map) j) z
  change (Limits.Sigma.map (fun _ : J ↦ diskPair.map) :)
      ((Sigma.ι (fun _ : J ↦ diskPair.snd) j :) z) =
    (Sigma.ι (fun _ : J ↦ diskPair.fst) j :) (boundary z) at hι
  change base (e.hom ((Sigma.ι (fun _ : J ↦ TopCat.of S) j :) z)) =
    k.hom ((Limits.Sigma.map (fun _ : J ↦ diskPair.map) :)
      ((Sigma.ι (fun _ : J ↦ diskPair.snd) j :) z))
  rw [hι]; dsimp only [e, k, Iso.trans_hom, TopCat.comp_app]
  have eq₁ := TopCat.sigmaIsoSigma_hom_ι_apply (fun _ : J ↦ TopCat.of S) j z
  have eq₂ := TopCat.sigmaIsoSigma_hom_ι_apply (fun _ : J ↦ TopCat.of D) j (boundary z)
  exact (congrArg base eq₁).trans ((param_boundary (separate J) j z).symm.trans
    (congrArg (unglued (J := J)) eq₂.symm))

private lemma separate_leg (j : J) : TopPair.sigmaι (fun _ : J ↦ diskPair) j ≫
    (separatePairIso (J := J)).hom = characteristic (separate J) j := by
  ext z
  · change (TopCat.sigmaIsoSigma (fun _ : J ↦ TopCat.of S)).hom
        (((Sigma.ι (fun _ : J ↦ TopCat.of S) j) :) z) = _
    exact TopCat.sigmaIsoSigma_hom_ι_apply ..
  · change unglued ((TopCat.sigmaIsoSigma (fun _ : J ↦ TopCat.of D)).hom
        (((Sigma.ι (fun _ : J ↦ TopCat.of D) j) :) z)) = _
    exact congrArg (unglued (J := J))
      (TopCat.sigmaIsoSigma_hom_ι_apply (fun _ : J ↦ TopCat.of D) j z)

private def changeBase : pair (separate J) ⟶ pair f :=
  pairMap (separate J) f (fold f) (fun _ _ ↦ rfl)

private lemma leg_change (j : J) :
    characteristic (separate J) j ≫ changeBase f = characteristic f j := by
  ext z
  · rfl
  · exact attach_param ..

set_option maxHeartbeats 600000 in
-- Comparing the two gradings unfolds the natural isomorphism on the actual pair.
private lemma nat_iso (n : ℕ) (R : AddCommGrpCat.{0}) :
    IsIso ((relativeSingularHomologyFunctor _ R n).map (changeBase f)) := by
  let E := singularHomologyIntData AddCommGrpCat R
  have : IsIso ((relativeSingularHomologyIntFunctor AddCommGrpCat R (n : ℤ)).map (changeBase f)) :=
    (show IsIso ((E.Hₚ (n : ℤ)).map (changeBase f)) from
      relative_attachment_iso (separate J) f (fold f) (fun _ _ ↦ rfl) E (n : ℤ))
  exact (NatIso.isIso_map_iff (relativeSingularHomologyNatToIntIso AddCommGrpCat R n)
    (changeBase f)).mp inferInstance

/-- **Relative homology separates the disks attached to a space.**

Attach a family of closed two-dimensional disks to a space $Y$ by arbitrary continuous
loops. For every abelian coefficient group $G$ and every degree $n\ge0$, the singular
homology of the resulting space $X$ relative to $Y$ is identified with the direct sum over the
disks of $H_n(D^2,S^1;G)$ by the isomorphism whose restriction to the summand of disk $j$ is
the map induced by the characteristic map $(D^2,S^1)\to(X,Y)$ of disk $j$.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 13(a), printed p. 156. -/
def relativeDisks (n : ℕ) (R : AddCommGrpCat.{0}) :
    (∐ fun _ : J ↦ (relativeSingularHomologyFunctor AddCommGrpCat R n).obj diskPair) ≅
      (relativeSingularHomologyFunctor AddCommGrpCat R n).obj (pair f) := by
  letI := nat_iso f n R
  exact relativeSingularHomologySigmaIso (fun _ : J ↦ diskPair) R n ≪≫
    (relativeSingularHomologyFunctor AddCommGrpCat R n).mapIso separatePairIso ≪≫
      asIso ((relativeSingularHomologyFunctor AddCommGrpCat R n).map (changeBase f))

lemma relativeDisks_leg (n : ℕ) (R : AddCommGrpCat.{0}) (j : J) :
    Sigma.ι (fun _ : J ↦ (relativeSingularHomologyFunctor AddCommGrpCat R n).obj diskPair) j ≫
      (relativeDisks f n R).hom =
      (relativeSingularHomologyFunctor AddCommGrpCat R n).map (characteristic f j) := by
  unfold relativeDisks; simp only [Iso.trans_hom, Functor.mapIso_hom, asIso_hom]
  rw [← Category.assoc, ← Category.assoc, relativeSingularHomologySigmaIso_hom_ι,
    ← Functor.map_comp, separate_leg, ← Functor.map_comp, leg_change]

end DiskFamily.Glued
