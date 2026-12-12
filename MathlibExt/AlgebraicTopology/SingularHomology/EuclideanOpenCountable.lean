/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Category.Grp.CountableColimit
public import MathlibExt.AlgebraicTopology.SingularHomology.Reduced
public import Mathlib.Analysis.InnerProductSpace.PiL2
import MathlibExt.AlgebraicTopology.EilenbergSteenrod.MayerVietorisExact
import MathlibExt.AlgebraicTopology.SingularHomology.IntegerTheory
import MathlibExt.AlgebraicTopology.SingularHomology.CompactCarriers
import Mathlib.Algebra.Category.Grp.Biproducts
import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.MapHomologicalComplex
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Category.TopCat.Opens

/-!
# Countability of the ordinary singular homology of Euclidean opens

Mayer–Vietoris gives countability on finite unions of convex opens. Each homology
class comes from a compact subset, which is contained in some finite union of cover
members. This does not require a locally finite cover.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  author's online edition, §3.3, Exercise 19, printed p. 259.
-/

public noncomputable section
open CategoryTheory Limits HomologicalComplex Set Topology
namespace AlgebraicTopology.OpenHomology

variable (G : AddCommGrpCat.{0})
private abbrev ordinary (n : ℕ) := (singularHomologyFunctor.{0} AddCommGrpCat.{0} n).obj G
private abbrev theory := (singularHomologyIntTheory.{0} G).obj
private abbrev small (X : Type) [TopologicalSpace X] :=
  ∀ z : ℤ, Countable ↥(((theory G).H z).obj (TopCat.of X))

private lemma pull {M N : AddCommGrpCat.{0}} (e : M ≅ N) (h : Countable N) : Countable M :=
  e.addCommGroupIsoToAddEquiv.injective.countable

private lemma transport {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (h : small G Y) : small G X :=
  fun z => pull (((theory G).H z).mapIso (TopCat.isoOfHomeo e)) (h z)

private lemma of_zero {M : AddCommGrpCat.{0}} (hz : IsZero M) : Countable M := by
  have := AddCommGrpCat.subsingleton_of_isZero hz
  infer_instance

private lemma of_nat {X : Type} [TopologicalSpace X]
    (h : ∀ n, Countable ↥((ordinary G n).obj (TopCat.of X))) : small G X := by
  intro z
  cases z with
  | ofNat n => exact pull ((singularHomologyNatToIntIso _ G n).app _) (h n)
  | negSucc k => exact of_zero (isZero_singularHomologyIntFunctor_of_neg _ G _ (by omega) _)

private lemma of_empty (X : Type) [TopologicalSpace X] [IsEmpty X] : small G X := by
  apply of_nat; intro n
  exact of_zero ((homologyFunctor AddCommGrpCat (.down ℕ) n).map_isZero
    (isZero_singularChainFunctor_of_isEmpty AddCommGrpCat G (TopCat.of X)))

private lemma of_contractible [Countable G] (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    small G X := by
  apply of_nat; intro n
  cases n with
  | zero => exact pull (singularHomologyZeroIso_of_contractible _ G X) inferInstance
  | succ n => exact of_zero (isZero_singularHomology_of_contractible _ G _ (Nat.succ_ne_zero _) X)

private lemma of_cover (U : OrderedTwoSetCover.{0}) (a : small G U.left) (b : small G U.right)
    (i : small G (U.left ∩ U.right : Set U.X)) : small G U.X := by
  intro z
  let E := theory G
  let L := (E.H z).obj (TopCat.of U.left)
  let R := (E.H z).obj (TopCat.of U.right)
  have : Countable L := a z
  have : Countable R := b z
  have hp : Countable ↥(L ⊞ R) := pull (AddCommGrpCat.biprodIsoProd L R)
    (inferInstanceAs (Countable (L × R)))
  let S := E.mayerVietorisSequence z U
  have he := TopPair.HomologyTheoryData.IsExact.exact_mayerVietorisSequence E z U
  let T := S.sc' he.toIsComplex 1 2 3
  exact @AddCommGrpCat.countable_middle T (he.exact 1) hp (i (z-1))

private lemma of_union {X : Type} [TopologicalSpace X] (A B : Set X) (ao : IsOpen A)
    (bo : IsOpen B) (a : small G A) (b : small G B) (i : small G (A ∩ B : Set X)) :
    small G (A ∪ B : Set X) := by
  let Y := ↥(A ∪ B)
  let U : OrderedTwoSetCover :=
    { X := TopCat.of Y
      left := Subtype.val ⁻¹' A
      right := Subtype.val ⁻¹' B
      interior_cover := by
        rw [(ao.preimage continuous_subtype_val).interior_eq,
          (bo.preimage continuous_subtype_val).interior_eq]; exact fun y _ => y.2 }
  have eq (s : Set X) (hs : s ⊆ A ∪ B) : ((Subtype.val : Y → X) ⁻¹' s) ≃ₜ s :=
    Topology.IsEmbedding.subtypeVal.homeomorphOfSubsetRange (by rwa [Subtype.range_coe])
  exact of_cover G U (transport G (eq A subset_union_left) a)
    (transport G (eq B subset_union_right) b)
    (transport G (eq (A ∩ B) (inter_subset_left.trans subset_union_left)) i)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma finite_stage [Countable G] {ι : Type*} (s : Finset ι) (U : ι → Set E)
    (ho : ∀ j ∈ s, IsOpen (U j)) (hc : ∀ j ∈ s, Convex ℝ (U j)) :
    small G (⋃ j ∈ s, U j : Set E) := by
  classical
  induction s using Finset.induction_on generalizing U with
  | empty =>
    rw [show (⋃ j ∈ (∅ : Finset ι), U j) = ∅ by simp]; exact of_empty G _
  | @insert a s ha ih =>
    have sub := Finset.subset_insert a s
    let B := ⋃ j ∈ s, U j
    have ob : IsOpen B := isOpen_biUnion fun j hj => ho j (sub hj)
    have sb := ih U (fun j hj => ho j (sub hj)) (fun j hj => hc j (sub hj))
    have sa : small G (U a) := by
      cases isEmpty_or_nonempty (U a) with
      | inl _ => exact of_empty G _
      | inr h =>
        let : ContractibleSpace (U a) := (hc a (Finset.mem_insert_self ..)).contractibleSpace
          (Set.nonempty_coe_sort.mp h)
        exact of_contractible G _
    have si := ih (fun j => U j ∩ U a) (fun j hj => (ho j (sub hj)).inter (ho a (by simp)))
      (fun j hj => (hc j (sub hj)).inter (hc a (by simp)))
    rw [show (⋃ j ∈ s, U j ∩ U a) = B ∩ U a by simp [B, iUnion_inter]] at si
    rw [show (⋃ j ∈ insert a s, U j) = B ∪ U a by ext y; simp [B, or_comm]]
    exact of_union G B (U a) ob (ho a (by simp)) sb sa si

-- Viewing integer modules as abelian groups commutes with both the singular chains
-- and their homology. This lets us use the compact-carrier theorem in ModuleCat.
private def compare (V : ModuleCat.{0} ℤ) (X : TopCat.{0}) (n : ℕ) :
    (forget₂ (ModuleCat ℤ) AddCommGrpCat).obj
      (((singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).obj V).obj X) ≅
      (ordinary ((forget₂ (ModuleCat ℤ) AddCommGrpCat).obj V) n).obj X := by
  let F := forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let K := ((singularChainComplexFunctor.{0} (ModuleCat.{0} ℤ)).obj V).obj X
  let e := (SSet.chainComplexFunctorObjCompMapIso.{0} F V).app (TopCat.toSSet.obj X)
  exact ((K.sc n).mapHomologyIso F).symm ≪≫ HomologicalComplex.homologyMapIso e n

private lemma finite_count [Countable G] {ι : Type*} (s : Finset ι) (U : ι → Set E)
    (ho : ∀ j, IsOpen (U j)) (hc : ∀ j, Convex ℝ (U j)) (n : ℕ) :
    Countable ↥((ordinary G n).obj (TopCat.of (⋃ j ∈ s, U j : Set E))) :=
  pull ((singularHomologyNatToIntIso _ G n).app _).symm
    (finite_stage G s U (fun j _ => ho j) (fun j _ => hc j) n)

/-- **A countable union of open convex sets has countable singular homology.**
Let a subset of a real normed vector space be the union of countably many open convex
sets. Its ordinary singular homology with any countable abelian coefficient group is
countable in every nonnegative degree. The union need not be connected, there need not
be a common point, and the empty family is allowed.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 19, printed p. 259, for integral homology of Euclidean opens. The cover
criterion with countable coefficient groups is derived here. -/
theorem countable_union [Countable G] {ι : Type} [Countable ι] (U : ι → Set E)
    (ho : ∀ j, IsOpen (U j)) (hc : ∀ j, Convex ℝ (U j)) (n : ℕ) :
    Countable ↥(((singularHomologyFunctor AddCommGrpCat.{0} n).obj G).obj
      (TopCat.of (⋃ i, U i : Set E))) := by
  classical
  let W := ⋃ i, U i
  let S (t : Finset ι) := ⋃ j ∈ t, U j
  let inc (t : Finset ι) : TopCat.of (S t) ⟶ TopCat.of W :=
    TopCat.subspaceInclOfSubset (X := TopCat.of E) (S := S t) (T := W) (fun x hx => by
      change x ∈ ⋃ j ∈ t, U j at hx; change x ∈ ⋃ j, U j
      obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp hx; exact mem_iUnion.mpr ⟨j,hj⟩)
  let V : ModuleCat.{0} ℤ := ModuleCat.of ℤ G
  let H := (singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) n).obj V
  have stages (t : Finset ι) : Countable ↥(H.obj (TopCat.of (S t))) :=
    pull (compare V _ n) (finite_count G t U ho hc n)
  let q (a : Σ t : Finset ι, H.obj (TopCat.of (S t))) : ↥(H.obj (TopCat.of W)) :=
    H.map (inc a.1) a.2
  have onto : Function.Surjective q := by
    intro x
    obtain ⟨K,hK,y,hy⟩ := exists_compact_carrier_homology V (TopCat.of W) n x
    have compactImage := hK.image (continuous_subtype_val : Continuous (Subtype.val : W → E))
    obtain ⟨t,ht⟩ := compactImage.elim_finite_subcover U ho
      (Set.image_subset_iff.mpr (fun z _ => z.property))
    let j : TopCat.of K ⟶ TopCat.of (S t) := TopCat.ofHom
      ⟨fun z => ⟨z.val.val, ht ⟨z.val,z.property,rfl⟩⟩,
        (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
    have eq : j ≫ inc t = TopCat.subspaceIncl K := rfl
    refine ⟨⟨t,H.map j y⟩,?_⟩
    change (H.map j ≫ H.map (inc t)) y = x
    rw [← H.map_comp, eq]; exact hy
  -- Pass from compact carriers to a surjection from the countable filtered colimit.
  let opens (t : Finset ι) : TopologicalSpace.Opens (TopCat.of E) :=
    ⟨S t, isOpen_biUnion fun j _ => ho j⟩
  have mono : Monotone opens := fun _ _ h => biUnion_subset_biUnion_left h
  let D := mono.functor ⋙ TopologicalSpace.Opens.toTopCat (TopCat.of E)
  let c : Cocone D := ⟨TopCat.of W, ⟨inc, fun _ _ _ => rfl⟩⟩
  let F := H ⋙ forget₂ (ModuleCat.{0} ℤ) AddCommGrpCat.{0}
  let d := F.mapCocone c
  let f := colimit.desc (D ⋙ F) d
  have : ∀ t, Countable ↥((D ⋙ F).obj t) := stages
  have := AddCommGrpCat.countable_filteredColimit (D ⋙ F)
  have covered : Function.Surjective f := by
    intro y; obtain ⟨⟨t,z⟩,rfl⟩ := onto y
    exact ⟨colimit.ι (D ⋙ F) t z, ConcreteCategory.congr_hom (colimit.ι_desc d t) z⟩
  exact pull (compare V (TopCat.of W) n).symm covered.countable

/-- **Ordinary integral singular homology of any Euclidean open set is countable.**
For each open subset of finite-dimensional real Euclidean space, every nonnegative-degree
ordinary integral singular homology group of the subset is countable. The open subset
need not be bounded, connected or nonempty; the dimension may be zero.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.3, Exercise 19, printed p. 259. -/
theorem euclidean (d : ℕ) (U : Set (EuclideanSpace ℝ (Fin d))) (hU : IsOpen U) (n : ℕ) :
    Countable ↥(singularHomologyℤ n (TopCat.of U)) := by
  classical
  choose r hr hs using fun x : U => Metric.isOpen_iff.mp hU x.val x.2
  let B (x : U) := Metric.ball x.val (r x)
  have cov : (⋃ x, B x) = U := by
    apply Set.Subset.antisymm (iUnion_subset fun x => hs x)
    intro x hx; exact mem_iUnion.mpr ⟨⟨x,hx⟩, Metric.mem_ball_self (hr ⟨x,hx⟩)⟩
  obtain ⟨t,ht,e⟩ := TopologicalSpace.isOpen_iUnion_countable B (fun _ => Metric.isOpen_ball)
  have : Countable t := ht.to_subtype
  have eq : (⋃ j : t, B j.val) = U := (iUnion_subtype ..).trans (e.trans cov)
  rw [← eq]
  exact countable_union (AddCommGrpCat.of ℤ) (fun j : t => B j.val) (fun _ => Metric.isOpen_ball)
    (fun j => convex_ball ..) n

end AlgebraicTopology.OpenHomology
