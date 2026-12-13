/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Sets.OpenCover
public import Mathlib.Algebra.Category.Grp.Colimits
public import MathlibExt.Topology.TDA.RipsCech
public import MathlibExt.Algebra.Homology.HomCochainComplex
public import MathlibExt.AlgebraicTopology.SingularHomology.Integral
public import MathlibExt.CategoryTheory.NerveHomotopy
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# Refinement maps on the cohomology of cover nerves

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §3.3,
  pp. 256–257, the definition of Čech cohomology following Corollary 3.46.
-/

@[expose] public noncomputable section

open CategoryTheory HomologicalComplex
open MathlibExt.Topology.TDA (mem_nerve)

universe u v

namespace AlgebraicTopology.CoverNerve

variable {X : Type v} {ι κ η : Type u}

abbrev Faces (U : ι → Set X) := {s : Finset ι // s ∈ MathlibExt.Topology.TDA.nerve U}

variable {U : ι → Set X} {V : κ → Set X} {W : η → Set X}

/-- **Face map of a refinement of set families.** Let $U=(U_i)_{i\in\iota}$ and
$V=(V_j)_{j\in\kappa}$ be families of subsets of a set $X$, and let $r:\kappa\to\iota$ satisfy
$V_j\subseteq U_{r(j)}$ for every $j$. The faces of the nerve of a family are the nonempty finite
sets of indices whose members have a common point of $X$, ordered by inclusion. Sending a face
$s$ of the nerve of $V$ to its image $r(s)$ gives an order-preserving map from the faces of the
nerve of $V$ to the faces of the nerve of $U$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 256–257, for open covers; the same face map applies to arbitrary
families of subsets. -/
def faceMap (r : κ → ι) (hr : ∀ j, V j ⊆ U (r j)) : Faces V →o Faces U := by
  classical
  refine ⟨fun s => ⟨s.1.image r, ?_⟩, fun _ _ h => Finset.image_mono r h⟩
  obtain ⟨hs, x, hx⟩ := mem_nerve.mp s.2
  refine ⟨hs.image _, x, ?_⟩
  intro i hi
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
  exact hr j (hx j hj)

lemma faceMap_id : faceMap (U := U) id (fun _ => subset_rfl) = OrderHom.id := by
  classical
  apply DFunLike.ext
  intro t
  exact Subtype.ext Finset.image_id

lemma faceMap_comp (r : κ → ι) (hr : ∀ j, V j ⊆ U (r j))
    (s : η → κ) (hs : ∀ k, W k ⊆ V (s k)) :
    faceMap (r ∘ s) (fun k => (hs k).trans (hr (s k))) = (faceMap r hr).comp (faceMap s hs) := by
  classical
  apply DFunLike.ext
  intro t
  exact Subtype.ext Finset.image_image.symm

/-- **Contiguity of two refinement choices.** Let $U=(U_i)_{i\in\iota}$ and
$V=(V_j)_{j\in\kappa}$ be families of subsets of a set $X$. The faces of the nerve of a family are
the nonempty finite sets of indices whose members have a common point of $X$. Let
$r,s:\kappa\to\iota$ satisfy $V_j\subseteq U_{r(j)}$ and $V_j\subseteq U_{s(j)}$ for every $j$.
Then for each face $t$ of the nerve of $V$, the union $r(t)\cup s(t)$ is a face of the nerve of
$U$. The assignments may give different vertex maps.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 256–257, for independence up to homotopy of a refinement of open
covers; the facewise contiguity statement for set families is derived here. -/
theorem union_mem_nerve (r s : κ → ι) (hr : ∀ j, V j ⊆ U (r j)) (hs : ∀ j, V j ⊆ U (s j))
    (t : Faces V) [DecidableEq ι] :
    t.1.image r ∪ t.1.image s ∈ MathlibExt.Topology.TDA.nerve U := by
  obtain ⟨ht, x, hx⟩ := mem_nerve.mp t.2
  refine ⟨(ht.image r).mono Finset.subset_union_left, x, ?_⟩
  intro i hi
  rcases Finset.mem_union.mp hi with h | h
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact hr j (hx j hj)
  · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
    exact hs j (hx j hj)

/-- **Cohomology of a subdivided cover nerve.** Let $U=(U_i)_{i\in\iota}$ be a family of subsets
of a set $X$, let $G$ be an abelian group and let $n\ge 0$. The faces of the nerve of $U$ are the
nonempty finite sets of indices whose members have a common point of $X$; they form a poset under
inclusion. Take the ordinary degree-$n$ simplicial cohomology with coefficients in $G$ of the
order complex of this poset. Simplices of this barycentric subdivision are flags of faces of the
cover nerve, with repetitions allowed as degeneracies.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 256–257, for the cohomology of a cover nerve; the subdivided
model is used here. -/
abbrev cohomology (U : ι → Set X) (G : AddCommGrpCat.{u}) (n : ℕ) : AddCommGrpCat.{u} :=
  ((homCochainComplexFunctor AddCommGrpCat G).obj
    (Opposite.op ((nerve (Faces U)).chainComplex singularIntegralCoefficients))).homology n

/-- **Refinement pullback on nerve cohomology.** Let $U=(U_i)_{i\in\iota}$ and
$V=(V_j)_{j\in\kappa}$ be families of subsets of a set $X$, and let $r:\kappa\to\iota$ satisfy
$V_j\subseteq U_{r(j)}$ for every $j$. Sending each face $s$ of the nerve of $V$, a nonempty
finite set of indices whose members have a common point of $X$, to its image $r(s)$ induces, for
every abelian coefficient group $G$ and every $n\ge 0$, a homomorphism from the degree-$n$
cohomology of the subdivided nerve of $U$ to that of $V$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 256–257, the transition maps for open covers. -/
def pullback (r : κ → ι) (hr : ∀ j, V j ⊆ U (r j)) (G : AddCommGrpCat.{u}) (n : ℕ) :
    cohomology U G n ⟶ cohomology V G n :=
  homologyMap ((homCochainComplexFunctor AddCommGrpCat G).map
    (SSet.chainComplexMap (nerveMap (faceMap r hr).toFunctor) singularIntegralCoefficients).op) n

/-- **Nerve cohomology maps do not depend on the refinement choice.**
Let $U=(U_i)_{i\in\iota}$ and $V=(V_j)_{j\in\kappa}$ be families of subsets of a set $X$. Write
$N(U)$ for the nerve of $U$, whose faces are the nonempty finite sets of indices whose members
have a common point of $X$, and $H^n(N(U);G)$ for its degree-$n$ cohomology with coefficients in
an abelian group $G$, taken in the face-poset model of its barycentric subdivision; likewise for
$V$. If $r,s:\kappa\to\iota$ satisfy $V_j\subseteq U_{r(j)}$ and $V_j\subseteq U_{s(j)}$ for
every $j$, the two induced homomorphisms from $H^n(N(U);G)$ to $H^n(N(V);G)$ agree for every
abelian group $G$ and every $n\ge 0$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 256–257, for the simplicial map between the nerves of open covers,
which is well-defined up to homotopy. Equality on cohomology for arbitrary set families is proved
here. -/
theorem pullback_eq (r s : κ → ι) (hr : ∀ j, V j ⊆ U (r j)) (hs : ∀ j, V j ⊆ U (s j))
    (G : AddCommGrpCat.{u}) (n : ℕ) : pullback r hr G n = pullback s hs G n := by
  classical
  let m : Faces V →o Faces U :=
    ⟨fun t => ⟨_, union_mem_nerve r s hr hs t⟩,
      fun _ _ h => Finset.union_subset_union (Finset.image_mono r h) (Finset.image_mono s h)⟩
  let α : (faceMap r hr).toFunctor ⟶ m.toFunctor := { app _ := homOfLE Finset.subset_union_left }
  let β : (faceMap s hs).toFunctor ⟶ m.toFunctor := { app _ := homOfLE Finset.subset_union_right }
  let h := (α.nerveHomotopy.chainComplexMap singularIntegralCoefficients).trans
    (β.nerveHomotopy.chainComplexMap singularIntegralCoefficients).symm
  exact h.homCochainComplex_homologyMap_eq G n

private abbrev cohomologyFunctor (G : AddCommGrpCat.{u}) (n : ℕ) :
    SSet.{u}ᵒᵖ ⥤ AddCommGrpCat.{u} :=
  ((SSet.chainComplexFunctor.{u} AddCommGrpCat.{u}).obj singularIntegralCoefficients.{u}).op ⋙
    homCochainComplexFunctor AddCommGrpCat G ⋙ homologyFunctor AddCommGrpCat (.up ℕ) n

@[simp] lemma pullback_id (U : ι → Set X) (G : AddCommGrpCat.{u}) (n : ℕ) :
    pullback id (U := U) (fun _ => subset_rfl) G n = 𝟙 _ := by
  change (cohomologyFunctor G n).map
    (nerveMap (faceMap (U := U) (V := U) id (fun _ => subset_rfl)).toFunctor).op = _
  rw [faceMap_id]
  change (cohomologyFunctor G n).map (nerveMap (𝟭 (Faces U))).op = _
  rw [nerveMap_id]
  exact (cohomologyFunctor G n).map_id _

lemma pullback_comp (r : κ → ι) (hr : ∀ j, V j ⊆ U (r j))
    (s : η → κ) (hs : ∀ k, W k ⊆ V (s k)) (G : AddCommGrpCat.{u}) (n : ℕ) :
    pullback (r ∘ s) (fun k => (hs k).trans (hr (s k))) G n =
      pullback r hr G n ≫ pullback s hs G n := by
  change (cohomologyFunctor G n).map
    (nerveMap (faceMap (r ∘ s) (fun k => (hs k).trans (hr (s k)))).toFunctor).op = _
  rw [faceMap_comp r hr s hs]
  change (cohomologyFunctor G n).map
    (nerveMap ((faceMap s hs).toFunctor ⋙ (faceMap r hr).toFunctor)).op = _
  rw [← nerveMap_comp]
  exact (cohomologyFunctor G n).map_comp _ _

section OpenCovers

open TopologicalSpace Limits

variable (Y : Type u) [TopologicalSpace Y]

-- Index by sets of opens rather than arbitrarily large indexing types.
structure Cover where
  members : Set (Opens Y)
  covers : IsOpenCover (fun i : members => i.val)

variable {Y}

abbrev Cover.family (U : Cover Y) (i : U.members) : Set Y := i.val

instance : Preorder (Cover Y) where
  le U V := ∀ j : V.members, ∃ i : U.members, V.family j ⊆ U.family i
  le_refl _ j := ⟨j, subset_rfl⟩
  le_trans _ _ _ h k j := by
    obtain ⟨i, hi⟩ := k j
    obtain ⟨l, hl⟩ := h i
    exact ⟨l, hi.trans hl⟩

instance : Nonempty (Cover Y) :=
  ⟨⟨{⊤}, top_le_iff.mp (fun x _ => Opens.mem_iSup.mpr ⟨⟨⊤, Set.mem_singleton _⟩, Set.mem_univ x⟩)⟩⟩

instance : IsDirectedOrder (Cover Y) where
  directed U V := by
    let S : Set (Opens Y) := Set.image2 (· ⊓ ·) U.members V.members
    let W : Cover Y := ⟨S, top_le_iff.mp (by
      intro x _
      obtain ⟨i, hi⟩ := U.covers.exists_mem x
      obtain ⟨j, hj⟩ := V.covers.exists_mem x
      exact Opens.mem_iSup.mpr ⟨⟨i.1 ⊓ j.1, ⟨i.1, i.2, j.1, j.2, rfl⟩⟩, hi, hj⟩)⟩
    refine ⟨W, ?_, ?_⟩
    · rintro ⟨_, i, hi, j, _, rfl⟩
      exact ⟨⟨i, hi⟩, Set.inter_subset_left⟩
    · rintro ⟨_, i, _, j, hj, rfl⟩
      exact ⟨⟨j, hj⟩, Set.inter_subset_right⟩

variable (Y)

/-- **Directed cohomology system of open-cover nerves.** Let $Y$ be a topological space, $G$ an
abelian group and $n\ge 0$. Here an open cover of $Y$ is a set of open subsets of $Y$ whose union
is $Y$. Order covers from coarser to finer by refinement: $U\le V$ when every member of $V$ is
contained in some member of $U$. Associate to each open cover its degree-$n$ nerve cohomology
with coefficients in $G$ in the subdivided model. The maps from coarser to finer covers are
induced by assigning to each finer open a containing coarser open.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 256–257. -/
def system (G : AddCommGrpCat.{u}) (n : ℕ) : Cover Y ⥤ AddCommGrpCat.{u} where
  obj U := cohomology U.family G n
  map f := pullback (fun j => (leOfHom f j).choose) (fun j => (leOfHom f j).choose_spec) G n
  map_id U := (pullback_eq _ id _ (fun _ => subset_rfl) G n).trans (pullback_id U.family G n)
  map_comp {U V W} f g := by
    let r := fun j => (leOfHom f j).choose
    let s := fun j => (leOfHom g j).choose
    have hr (j) : V.family j ⊆ U.family (r j) := (leOfHom f j).choose_spec
    have hs (j) : W.family j ⊆ V.family (s j) := (leOfHom g j).choose_spec
    exact (pullback_eq _ (r ∘ s) _ (fun k => (hs k).trans (hr (s k))) G n).trans
      (pullback_comp r hr s hs G n)

/-- **Čech cohomology by open-cover nerves.** For a topological space $Y$, an abelian group $G$
and $n\ge 0$, the degree-$n$ Čech cohomology group is the direct limit of the groups
$H^n(N(U);G)$ over all open covers $U$ of $Y$ ordered by refinement. Here $N(U)$ is the nerve of
$U$, whose faces are the nonempty finite sets of members of $U$ with a common point, and
$H^n(N(U);G)$ is its degree-$n$ cohomology with coefficients in $G$. The covers are sets of opens
and the cohomology of each nerve is taken in its barycentric subdivision.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 257, definition of Čech cohomology. -/
def cechCohomology (G : AddCommGrpCat.{u}) (n : ℕ) : AddCommGrpCat.{u} :=
  colimit (system Y G n)

/-- **Compatibility of cover classes in Čech cohomology.** Let $Y$ be a topological space, with
open covers taken as sets of open subsets of $Y$. Let $U$ and $V$ be open covers of $Y$ and let
$r$ assign to each member of $V$ a member of $U$ containing it, so that $V$ refines $U$. For an
abelian group $G$ and $n\ge 0$, pulling a degree-$n$ nerve cohomology class of $U$ back to $V$
along $r$ and then passing to Čech cohomology gives the same result as passing directly from $U$,
for every such $r$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, pp. 256–257, for the direct limit along refinement pullbacks. -/
theorem pullback_ι (U V : Cover Y) (r : V.members → U.members)
    (hr : ∀ j, V.family j ⊆ U.family (r j)) (G : AddCommGrpCat.{u}) (n : ℕ) :
    pullback r hr G n ≫ colimit.ι (system Y G n) V = colimit.ι (system Y G n) U := by
  let h : U ≤ V := fun j => ⟨r j, hr j⟩
  have e : pullback r hr G n = (system Y G n).map (homOfLE h) :=
    pullback_eq r _ hr _ G n
  rw [e]
  exact colimit.w (system Y G n) (homOfLE h)

end OpenCovers

end AlgebraicTopology.CoverNerve
