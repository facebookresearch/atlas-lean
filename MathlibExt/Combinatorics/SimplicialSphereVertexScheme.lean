/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Convex.SimplicialComplex.Barycentric
public import MathlibExt.Combinatorics.EulerianComplexDehnSommerville
public import MathlibExt.Combinatorics.SimplicialSphereShared
import Mathlib.Data.Set.Countable

/-!
# The vertex scheme of a finite geometric simplicial complex

A geometric simplicial complex `K` in a module `E` (`Geometry.SimplicialComplex 𝕜 E`) with
finitely many faces has finitely many vertices. Labelling them injectively by natural numbers
(`vertexLabel`) turns its faces into finite subsets of `ℕ`; together with the empty set they form
the vertex scheme `vertexScheme K`, a finite abstract simplicial complex in the sense of
`RationalSimplicialHomologyShared.IsSimplicialComplex`, with the empty face included.

The map `s ↦ s.image (vertexLabel K)` is a bijection from the faces of `K` onto the nonempty
members of `vertexScheme K` (`bijOn_image`) that preserves sizes, inclusions and facets, so face
counts, h-vectors and the Euler relations of `K` can be read off `vertexScheme K`
(`isEulerian_vertexScheme_iff`). For a finite simplicial sphere `X` this identifies `faceCount`,
`extendedFaceCount` and `hVector` of `SimplicialSphereShared` with the corresponding quantities of
`vertexScheme X.K`, and reduces the Dehn–Sommerville equations for `X` to the Euler relations of
`vertexScheme X.K` (`hVector_eq_hVector_sub_of_isEulerian`).
-/

@[expose] public section

open Finset MathlibExt.Combinatorics.RationalSimplicialHomologyShared
  MathlibExt.Combinatorics.SimplicialSphereShared
open Geometry.SimplicialComplex (vertices_finite)

namespace MathlibExt.Combinatorics.VertexScheme

variable {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E] [Module 𝕜 E]
  {K : Geometry.SimplicialComplex 𝕜 E} {s t : Finset E}

/-! ### Labelling the vertices -/

/-- **Vertex labelling.** For a geometric simplicial complex $K$ in a $𝕜$-module $E$, a function
$E \to \mathbb{N}$ chosen (with the axiom of choice) among those injective on the vertex set of
$K$ when such a function exists, that is when $K$ has countably many vertices, and the constant
function $0$ otherwise. -/
noncomputable def vertexLabel (K : Geometry.SimplicialComplex 𝕜 E) : E → ℕ :=
  haveI := Classical.dec (∃ f : E → ℕ, Set.InjOn f K.vertices)
  if h : ∃ f : E → ℕ, Set.InjOn f K.vertices then h.choose else fun _ => 0

/-- Every point of a face of a geometric simplicial complex $K$ is a vertex of $K$. -/
theorem coe_subset_vertices (hs : s ∈ K.faces) : (s : Set E) ⊆ K.vertices := by
  rw [Geometry.SimplicialComplex.vertices_eq]
  exact Set.subset_biUnion_of_mem (u := fun s : Finset E => (s : Set E)) hs

/-- If a geometric simplicial complex $K$ has countably many vertices, then `vertexLabel K` is
injective on the vertex set of $K$. -/
theorem vertexLabel_injOn (hK : K.vertices.Countable) :
    Set.InjOn (vertexLabel K) K.vertices := by
  have h := Set.countable_iff_exists_injOn.1 hK
  rw [vertexLabel, dite_eq_left h]
  exact h.choose_spec

/-! ### The vertex scheme -/

/-- **Vertex scheme.** For a geometric simplicial complex $K$ in a $𝕜$-module $E$ with finitely
many faces, the finite family of finite subsets of $\mathbb{N}$ consisting of the empty set and
the images $\ell(s)$ of the faces $s$ of $K$ under the vertex labelling $\ell$ = `vertexLabel K`.
When $K$ has infinitely many faces it is $\{\emptyset\}$. -/
noncomputable def vertexScheme (K : Geometry.SimplicialComplex 𝕜 E) : Finset (Finset ℕ) :=
  haveI := Classical.dec K.faces.Finite
  if h : K.faces.Finite then insert ∅ (h.toFinset.image (Finset.image (vertexLabel K))) else {∅}

/-- For $K$ with finitely many faces, `vertexScheme K` is the empty set together with the images
of the faces of $K$ under `vertexLabel K`. -/
theorem vertexScheme_eq (hK : K.faces.Finite) :
    vertexScheme K = insert ∅ (hK.toFinset.image (Finset.image (vertexLabel K))) := by
  rw [vertexScheme, dite_eq_left hK]

/-- The empty set belongs to the vertex scheme of every geometric simplicial complex. -/
theorem empty_mem_vertexScheme : ∅ ∈ vertexScheme K := by
  unfold vertexScheme
  split_ifs <;> simp

/-- For $K$ with finitely many faces, a finite set $\tau \subseteq \mathbb{N}$ belongs to
`vertexScheme K` if and only if $\tau = \emptyset$ or $\tau$ is the image of a face of $K$ under
`vertexLabel K`. -/
theorem mem_vertexScheme (hK : K.faces.Finite) {τ : Finset ℕ} :
    τ ∈ vertexScheme K ↔ τ = ∅ ∨ ∃ s ∈ K.faces, s.image (vertexLabel K) = τ := by
  rw [vertexScheme_eq hK, mem_insert, mem_image]
  simp only [Set.Finite.mem_toFinset]

/-- For $K$ with finitely many faces, the image of a face of $K$ under `vertexLabel K` belongs to
`vertexScheme K`. -/
theorem image_mem_vertexScheme (hK : K.faces.Finite) (hs : s ∈ K.faces) :
    s.image (vertexLabel K) ∈ vertexScheme K :=
  (mem_vertexScheme hK).2 (Or.inr ⟨s, hs, rfl⟩)

/-- For $K$ with finitely many faces and faces $s, t$ of $K$, the image of $s$ under
`vertexLabel K` is contained in that of $t$ if and only if $s \subseteq t$. -/
theorem image_subset_image_iff (hK : K.faces.Finite) (hs : s ∈ K.faces) (ht : t ∈ K.faces) :
    s.image (vertexLabel K) ⊆ t.image (vertexLabel K) ↔ s ⊆ t := by
  rw [← coe_subset, coe_image, coe_image, ← coe_subset]
  exact (vertexLabel_injOn (vertices_finite hK).countable).image_subset_image_iff
    (coe_subset_vertices hs) (coe_subset_vertices ht)

/-- For $K$ with finitely many faces, the map $s \mapsto$ `s.image (vertexLabel K)` is injective
on the faces of $K$. -/
theorem image_injOn (hK : K.faces.Finite) :
    Set.InjOn (fun s : Finset E => s.image (vertexLabel K)) K.faces := by
  intro s hs t ht hst
  exact Subset.antisymm ((image_subset_image_iff hK hs ht).1 (le_of_eq hst))
    ((image_subset_image_iff hK ht hs).1 (le_of_eq hst.symm))

/-- For $K$ with finitely many faces, the image of a face $s$ of $K$ under `vertexLabel K` has
as many elements as $s$. -/
theorem card_image (hK : K.faces.Finite) (hs : s ∈ K.faces) :
    (s.image (vertexLabel K)).card = s.card :=
  card_image_of_injOn ((vertexLabel_injOn (vertices_finite hK).countable).mono
    (coe_subset_vertices hs))

/-- The image of a face of a geometric simplicial complex $K$ under `vertexLabel K` is
nonempty. -/
theorem image_nonempty (hs : s ∈ K.faces) : (s.image (vertexLabel K)).Nonempty :=
  (Geometry.SimplicialComplex.nonempty_of_mem_faces hs).image _

/-- The image of a face of a geometric simplicial complex $K$ under `vertexLabel K` is not the
empty set. -/
theorem image_ne_empty (hs : s ∈ K.faces) : s.image (vertexLabel K) ≠ ∅ :=
  (image_nonempty hs).ne_empty

/-- For $K$ with finitely many faces, the nonempty members of `vertexScheme K` are exactly the
images of the faces of $K$ under `vertexLabel K`. -/
theorem erase_empty_vertexScheme (hK : K.faces.Finite) :
    (vertexScheme K).erase ∅ = hK.toFinset.image (Finset.image (vertexLabel K)) := by
  rw [vertexScheme_eq hK, erase_insert]
  rw [mem_image]
  rintro ⟨s, hs, h⟩
  exact image_ne_empty ((Set.Finite.mem_toFinset hK).1 hs) h

/-- For $K$ with finitely many faces, a finite set $\tau \subseteq \mathbb{N}$ is a nonempty
member of `vertexScheme K` if and only if it is the image of a face of $K$ under
`vertexLabel K`. -/
theorem mem_vertexScheme_and_ne_empty (hK : K.faces.Finite) {τ : Finset ℕ} :
    τ ∈ vertexScheme K ∧ τ ≠ ∅ ↔ ∃ s ∈ K.faces, s.image (vertexLabel K) = τ := by
  rw [and_comm, ← mem_erase, erase_empty_vertexScheme hK, mem_image]
  simp only [Set.Finite.mem_toFinset]

/-- For $K$ with finitely many faces, the map $s \mapsto$ `s.image (vertexLabel K)` is a bijection
from the faces of $K$ onto the nonempty members of `vertexScheme K`. -/
theorem bijOn_image (hK : K.faces.Finite) :
    Set.BijOn (fun s : Finset E => s.image (vertexLabel K)) K.faces
      ↑((vertexScheme K).erase ∅) := by
  refine ⟨fun s hs => ?_, image_injOn hK, fun τ hτ => ?_⟩
  · rw [mem_coe, mem_erase]
    exact ⟨image_ne_empty hs, image_mem_vertexScheme hK hs⟩
  · rw [mem_coe, mem_erase] at hτ
    exact (mem_vertexScheme_and_ne_empty hK).1 ⟨hτ.2, hτ.1⟩

/-- For $K$ with finitely many faces, `vertexScheme K` is closed under taking subsets. -/
theorem isSimplicialComplex_vertexScheme (hK : K.faces.Finite) :
    IsSimplicialComplex (vertexScheme K) := by
  intro σ hσ τ hτσ
  rcases (mem_vertexScheme hK).1 hσ with rfl | ⟨s, hs, rfl⟩
  · rw [subset_empty.1 hτσ]
    exact empty_mem_vertexScheme
  obtain ⟨s', hs's, rfl⟩ := subset_image_iff.1 hτσ
  rcases s'.eq_empty_or_nonempty with rfl | hne
  · rw [image_empty]
    exact empty_mem_vertexScheme
  · exact image_mem_vertexScheme hK (K.down_closed hs hs's hne)

/-- For $K$ with finitely many faces and a face $s$ of $K$, the image of $s$ under
`vertexLabel K` is a facet of `vertexScheme K` (a member maximal under inclusion) if and only if
$s$ is a facet of $K$. -/
theorem isFacet_image_iff (hK : K.faces.Finite) (hs : s ∈ K.faces) :
    IsFacet (vertexScheme K) (s.image (vertexLabel K)) ↔ s ∈ K.facets := by
  rw [IsFacet, Geometry.SimplicialComplex.mem_facets]
  refine ⟨fun h => ⟨hs, fun t ht hst => ?_⟩,
    fun h => ⟨image_mem_vertexScheme hK hs, fun G hG hsG => ?_⟩⟩
  · have := h.2 _ (image_mem_vertexScheme hK ht) ((image_subset_image_iff hK hs ht).2 hst)
    exact (image_injOn hK ht hs this).symm
  · rcases (mem_vertexScheme hK).1 hG with rfl | ⟨t, ht, rfl⟩
    · exact absurd (subset_empty.1 hsG) (image_ne_empty hs)
    · rw [h.2 t ht ((image_subset_image_iff hK hs ht).1 hsG)]

/-- For $K$ with finitely many faces and at least one face, the facets of `vertexScheme K` are
exactly the images of the facets of $K$ under `vertexLabel K`. -/
theorem isFacet_vertexScheme_iff (hK : K.faces.Finite) (hne : K.faces.Nonempty)
    {τ : Finset ℕ} :
    IsFacet (vertexScheme K) τ ↔ ∃ s ∈ K.facets, s.image (vertexLabel K) = τ := by
  constructor
  · intro h
    rcases (mem_vertexScheme hK).1 h.1 with rfl | ⟨s, hs, rfl⟩
    · obtain ⟨s, hs⟩ := hne
      exact absurd (h.2 _ (image_mem_vertexScheme hK hs) (empty_subset _)) (image_ne_empty hs)
    · exact ⟨s, (isFacet_image_iff hK hs).1 h, rfl⟩
  · rintro ⟨s, hs, rfl⟩
    exact (isFacet_image_iff hK (Geometry.SimplicialComplex.facets_subset hs)).2 hs

/-! ### Face counts -/

/-- The only member of `vertexScheme K` with no elements is the empty set. -/
theorem facesOfCard_vertexScheme_zero : facesOfCard (vertexScheme K) 0 = {∅} := by
  ext τ
  rw [facesOfCard, mem_filter, mem_singleton, card_eq_zero]
  exact ⟨And.right, fun h => ⟨h ▸ empty_mem_vertexScheme, h⟩⟩

/-- Exactly one member of `vertexScheme K` has no elements. -/
theorem card_facesOfCard_vertexScheme_zero : (facesOfCard (vertexScheme K) 0).card = 1 := by
  rw [facesOfCard_vertexScheme_zero, card_singleton]

/-- For $K$ with finitely many faces and $k \in \mathbb{N}$, the members of `vertexScheme K` with
$k + 1$ elements are the images under `vertexLabel K` of the faces of $K$ with $k + 1$
points. -/
theorem facesOfCard_vertexScheme_succ (hK : K.faces.Finite) (k : ℕ) :
    facesOfCard (vertexScheme K) (k + 1) =
      (hK.toFinset.filter (·.card = k + 1)).image (Finset.image (vertexLabel K)) := by
  ext τ
  simp only [facesOfCard, mem_filter, mem_image, Set.Finite.mem_toFinset]
  constructor
  · rintro ⟨hτ, hcard⟩
    rcases (mem_vertexScheme hK).1 hτ with rfl | ⟨s, hs, rfl⟩
    · simp at hcard
    · exact ⟨s, ⟨hs, by rw [← card_image hK hs, hcard]⟩, rfl⟩
  · rintro ⟨s, ⟨hs, hcard⟩, rfl⟩
    exact ⟨image_mem_vertexScheme hK hs, by rw [card_image hK hs, hcard]⟩

/-- For $K$ with finitely many faces and $k \in \mathbb{N}$, the number of members of
`vertexScheme K` with $k + 1$ elements is the number of faces of $K$ with $k + 1$ points. -/
theorem card_facesOfCard_vertexScheme_succ (hK : K.faces.Finite) (k : ℕ) :
    (facesOfCard (vertexScheme K) (k + 1)).card =
      {s : Finset E | s ∈ K.faces ∧ s.card = k + 1}.ncard := by
  rw [facesOfCard_vertexScheme_succ hK, card_image_of_injOn
    ((image_injOn hK).mono fun s hs => ((Set.Finite.mem_toFinset hK).1 (mem_filter.1 hs).1)),
    ← Set.ncard_coe_finset]
  congr 1
  ext s
  simp

/-! ### Sums over the vertex scheme -/

/-- For $K$ with finitely many faces and $g$ a function from finite subsets of $\mathbb{N}$ to an
additive commutative monoid,
$\sum_{G \in \mathrm{vertexScheme}(K)} g(G) = g(\emptyset) + \sum_{t} g(\ell(t))$, the last sum
running over the faces $t$ of $K$, with $\ell$ = `vertexLabel K`. -/
theorem sum_vertexScheme {M : Type*} [AddCommMonoid M] (hK : K.faces.Finite)
    (g : Finset ℕ → M) :
    ∑ G ∈ vertexScheme K, g G = g ∅ + ∑ t ∈ hK.toFinset, g (t.image (vertexLabel K)) := by
  rw [← add_sum_erase _ _ empty_mem_vertexScheme, erase_empty_vertexScheme hK,
    sum_image fun s hs t ht => image_injOn hK ((Set.Finite.mem_toFinset hK).1 hs)
      ((Set.Finite.mem_toFinset hK).1 ht)]

/-- For $K$ with finitely many faces, a face $s$ of $K$ and $g$ a function from finite subsets of
$\mathbb{N}$ to an additive commutative monoid, with $\ell$ = `vertexLabel K`,
$$\sum_{G \in \mathrm{vertexScheme}(K),\ \ell(s) \subseteq G} g(G) =
  \sum_{t \text{ a face of } K,\ s \subseteq t} g(\ell(t)).$$ -/
theorem sum_vertexScheme_image_subset [DecidableEq E] {M : Type*} [AddCommMonoid M]
    (hK : K.faces.Finite) (hs : s ∈ K.faces) (g : Finset ℕ → M) :
    ∑ G ∈ vertexScheme K with s.image (vertexLabel K) ⊆ G, g G =
      ∑ t ∈ hK.toFinset with s ⊆ t, g (t.image (vertexLabel K)) := by
  rw [sum_filter, sum_vertexScheme hK, ite_eq_right (fun h => image_ne_empty hs (subset_empty.1 h)),
    zero_add, sum_filter]
  refine sum_congr rfl fun t ht => ?_
  exact if_congr (image_subset_image_iff hK hs ((Set.Finite.mem_toFinset hK).1 ht)) rfl rfl

/-- **Euler sums at a face.** For $K$ with finitely many faces and a face $s$ of $K$, with
$\ell$ = `vertexLabel K`,
$$\sum_{G \in \mathrm{vertexScheme}(K),\ \ell(s) \subseteq G} (-1)^{\#G - \#\ell(s)} =
  \sum_{t \text{ a face of } K,\ s \subseteq t} (-1)^{\#t - \#s}.$$ -/
theorem sum_neg_one_pow_vertexScheme_image_subset [DecidableEq E] (hK : K.faces.Finite)
    (hs : s ∈ K.faces) :
    ∑ G ∈ vertexScheme K with s.image (vertexLabel K) ⊆ G,
        (-1 : ℤ) ^ (G.card - (s.image (vertexLabel K)).card) =
      ∑ t ∈ hK.toFinset with s ⊆ t, (-1 : ℤ) ^ (t.card - s.card) := by
  rw [sum_vertexScheme_image_subset hK hs, card_image hK hs]
  refine sum_congr rfl fun t ht => ?_
  rw [card_image hK ((Set.Finite.mem_toFinset hK).1 (mem_filter.1 ht).1)]

/-- **Euler sum at the empty face.** For $K$ with finitely many faces,
$$\sum_{G \in \mathrm{vertexScheme}(K),\ \emptyset \subseteq G} (-1)^{\#G - \#\emptyset} =
  1 + \sum_{t \text{ a face of } K} (-1)^{\#t}.$$ -/
theorem sum_neg_one_pow_vertexScheme_empty_subset (hK : K.faces.Finite) :
    ∑ G ∈ vertexScheme K with ∅ ⊆ G, (-1 : ℤ) ^ (G.card - (∅ : Finset ℕ).card) =
      1 + ∑ t ∈ hK.toFinset, (-1 : ℤ) ^ t.card := by
  simp only [empty_subset, filter_true, card_empty, Nat.sub_zero]
  rw [sum_vertexScheme hK, card_empty, pow_zero]
  congr 1
  refine sum_congr rfl fun t ht => ?_
  rw [card_image hK ((Set.Finite.mem_toFinset hK).1 ht)]

/-- **Eulerian vertex schemes.** Let $K$ be a geometric simplicial complex with finitely many
faces and at least one face, and let $d \in \mathbb{N}$. Then `vertexScheme K` is Eulerian of rank
$d + 1$ (`EulerianComplex.IsEulerian`) if and only if

* every facet of $K$ has exactly $d$ points,
* $1 + \sum_{t} (-1)^{\#t} = (-1)^d$, the sum running over the faces $t$ of $K$, and
* for every face $s$ of $K$, $\sum_{t \supseteq s} (-1)^{\#t - \#s} = (-1)^{d - \#s}$, the sum
  running over the faces $t$ of $K$ containing $s$. -/
theorem isEulerian_vertexScheme_iff [DecidableEq E] (hK : K.faces.Finite)
    (hne : K.faces.Nonempty) {d : ℕ} :
    EulerianComplex.IsEulerian (vertexScheme K) d ↔
      (∀ s ∈ K.facets, s.card = d) ∧ 1 + ∑ t ∈ hK.toFinset, (-1 : ℤ) ^ t.card = (-1) ^ d ∧
        ∀ s ∈ K.faces, ∑ t ∈ hK.toFinset with s ⊆ t, (-1 : ℤ) ^ (t.card - s.card) =
          (-1) ^ (d - s.card) := by
  constructor
  · rintro ⟨hfacet, hsum⟩
    refine ⟨fun s hs => ?_, ?_, fun s hs => ?_⟩
    · have hs' := Geometry.SimplicialComplex.facets_subset hs
      rw [← card_image hK hs']
      exact hfacet _ ((isFacet_image_iff hK hs').2 hs)
    · have h := hsum ∅ empty_mem_vertexScheme
      rwa [sum_neg_one_pow_vertexScheme_empty_subset hK, card_empty, Nat.sub_zero] at h
    · have h := hsum _ (image_mem_vertexScheme hK hs)
      rwa [sum_neg_one_pow_vertexScheme_image_subset hK hs, card_image hK hs] at h
  · rintro ⟨hfacet, hempty, hsum⟩
    refine ⟨fun F hF => ?_, fun F hF => ?_⟩
    · obtain ⟨s, hs, rfl⟩ := (isFacet_vertexScheme_iff hK hne).1 hF
      rw [card_image hK (Geometry.SimplicialComplex.facets_subset hs)]
      exact hfacet s hs
    · rcases (mem_vertexScheme hK).1 hF with rfl | ⟨s, hs, rfl⟩
      · rw [sum_neg_one_pow_vertexScheme_empty_subset hK, card_empty, Nat.sub_zero]
        exact hempty
      · rw [sum_neg_one_pow_vertexScheme_image_subset hK hs, card_image hK hs]
        exact hsum s hs

/-! ### Finite simplicial spheres -/

variable {d : ℕ} (X : FiniteSimplicialSphere d)

/-- For a finite simplicial $(d-1)$-sphere $X$ and $k \in \mathbb{N}$, the face number $f_k(X)$
is the number of members of `vertexScheme X.K` with $k + 1$ elements. -/
theorem faceCount_eq_card_facesOfCard (k : ℕ) :
    faceCount X k = (facesOfCard (vertexScheme X.K) (k + 1)).card :=
  (card_facesOfCard_vertexScheme_succ X.finite_faces k).symm

/-- For a finite simplicial $(d-1)$-sphere $X$ and $i \in \mathbb{N}$, the extended face number
$f_{i-1}(X)$ (with $f_{-1}(X) = 1$) is the number of members of `vertexScheme X.K` with $i$
elements. -/
theorem extendedFaceCount_eq_card_facesOfCard (i : ℕ) :
    extendedFaceCount X i = (facesOfCard (vertexScheme X.K) i).card := by
  rcases i with _ | i
  · rw [extendedFaceCount, ite_eq_left rfl, card_facesOfCard_vertexScheme_zero]
  · rw [extendedFaceCount, ite_eq_right (Nat.succ_ne_zero i), Nat.add_sub_cancel,
      faceCount_eq_card_facesOfCard]

/-- For a finite simplicial $(d-1)$-sphere $X$ and $j \in \mathbb{N}$, the entry $h_j(X)$ of the
h-vector of $X$ equals the entry `EulerianComplex.hVector (vertexScheme X.K) d j` of the h-vector
of its vertex scheme. -/
theorem hVector_eq_hVector_vertexScheme (j : ℕ) :
    hVector X j = EulerianComplex.hVector (vertexScheme X.K) d j := by
  rw [hVector, EulerianComplex.hVector]
  refine sum_congr rfl fun i _ => ?_
  rw [extendedFaceCount_eq_card_facesOfCard]

/-- **Dehn–Sommerville from the Euler relations.** Let $X$ be a finite simplicial $(d-1)$-sphere
whose vertex scheme is Eulerian of rank $d + 1$: every facet of `vertexScheme X.K` has $d$
elements and $\sum_{G \supseteq F} (-1)^{\#G - \#F} = (-1)^{d - \#F}$ for every member $F$, the
sum running over the members $G$ of `vertexScheme X.K` containing $F$. Then
$h_j(X) = h_{d-j}(X)$ for every $j \le d$. -/
theorem hVector_eq_hVector_sub_of_isEulerian
    (hE : EulerianComplex.IsEulerian (vertexScheme X.K) d) {j : ℕ} (hj : j ≤ d) :
    hVector X j = hVector X (d - j) := by
  rw [hVector_eq_hVector_vertexScheme, hVector_eq_hVector_vertexScheme]
  exact EulerianComplex.hVector_eq_hVector_sub
    (isSimplicialComplex_vertexScheme X.finite_faces) hE hj

end MathlibExt.Combinatorics.VertexScheme
