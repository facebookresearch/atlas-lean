/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.SingularComparisonChains
public import MathlibExt.AlgebraicTopology.SingularHomology.SingularSubdivision.Geometry
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import Mathlib.Analysis.Convex.SimplicialComplex.Basic
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Generator.Basic

/-!
# The simplicial-to-singular comparison map of a geometric simplicial complex

Let `L` be a geometric simplicial complex in a real normed space `E` with finitely many faces,
`ι : E → ℕ` a labelling of its vertices and `p : ℕ → E` with `p (ι x) = x` for every vertex `x`.
The labelled faces `labelFaces L hL ι` (the label sets of the faces of `L`) form an interval-closed
family of finite subsets of `ℕ`, and `faceChainMap` is the chain map from its rational simplicial
chain complex (`simplicialChainComplex`) to the rational singular chain complex of `|L|` sending
a labelled face `{g₀ < ⋯ < gₙ}` to the affine singular simplex with vertices `p g₀, …, p gₙ`
(`faceSimplex`). It is natural in subcomplexes (`faceChainMap_naturality`).
-/

@[expose] public section

open Finset CategoryTheory Limits Simplicial
open MathlibExt.Combinatorics.RationalSimplicialHomologyShared
open _root_.AlgebraicTopology

namespace MathlibExt.AlgebraicTopology.SimplicialComplex

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Labelled faces.** For a geometric simplicial complex $L$ with finitely many faces and a
labelling $\iota : E \to \mathbb{N}$, the finite family of the label sets $\iota(s)$ of the faces
$s$ of $L$ (all nonempty). -/
noncomputable def labelFaces (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (ι : E → ℕ) :
    Finset (Finset ℕ) :=
  hL.toFinset.image (Finset.image ι)

section Labels

variable {L : Geometry.SimplicialComplex ℝ E} {hL : L.faces.Finite} {ι : E → ℕ}
  {p : ℕ → E}

/-- A finite set of labels is a labelled face exactly when it is the image of a face. -/
theorem mem_labelFaces {G : Finset ℕ} :
    G ∈ labelFaces L hL ι ↔ ∃ s ∈ L.faces, s.image ι = G := by
  simp [labelFaces]

/-- When $p \circ \iota$ fixes the vertices of $L$, applying $p$ to the labels of a face of $L$
recovers the face. -/
theorem image_eq_of_mem_labelFaces [DecidableEq E] (hp : ∀ x ∈ L.vertices, p (ι x) = x)
    {s : Finset E}
    (hs : s ∈ L.faces) : (s.image ι).image p = s := by
  rw [image_image]
  conv_rhs => rw [← image_id (s := s)]
  refine image_congr fun x hx => hp x ?_
  exact L.down_closed hs (singleton_subset_iff.2 hx) (singleton_nonempty x)

/-- When $p \circ \iota$ fixes the vertices of $L$, the image under $p$ of a labelled face is a
face of $L$. -/
theorem image_mem_faces_of_mem_labelFaces [DecidableEq E] (hp : ∀ x ∈ L.vertices, p (ι x) = x)
    {G : Finset ℕ}
    (hG : G ∈ labelFaces L hL ι) : G.image p ∈ L.faces := by
  obtain ⟨s, hs, rfl⟩ := mem_labelFaces.1 hG
  rwa [image_eq_of_mem_labelFaces hp hs]

/-- The empty set is not a labelled face of a geometric simplicial complex. -/
theorem empty_notMem_labelFaces : ∅ ∉ labelFaces L hL ι := by
  intro h
  obtain ⟨s, hs, h⟩ := mem_labelFaces.1 h
  exact L.empty_notMem (image_eq_empty.1 h ▸ hs)

/-- When $p \circ \iota$ fixes the vertices of $L$, a nonempty subset of a labelled face is a
labelled face. -/
theorem mem_labelFaces_of_subset (hp : ∀ x ∈ L.vertices, p (ι x) = x) {G H : Finset ℕ}
    (hG : G ∈ labelFaces L hL ι) (hHG : H ⊆ G) (hH : H.Nonempty) : H ∈ labelFaces L hL ι := by
  classical
  obtain ⟨s, hs, rfl⟩ := mem_labelFaces.1 hG
  refine mem_labelFaces.2 ⟨H.image p, L.down_closed hs ?_ (hH.image p), ?_⟩
  · rw [← image_eq_of_mem_labelFaces hp hs]; exact image_subset_image hHG
  · ext y; simp only [mem_image]
    constructor
    · rintro ⟨x, ⟨h, hh, rfl⟩, rfl⟩
      obtain ⟨z, hz, rfl⟩ := mem_image.1 (hHG hh)
      rw [hp z (L.down_closed hs (singleton_subset_iff.2 hz) (singleton_nonempty z))]; exact hh
    · intro hy
      obtain ⟨z, hz, rfl⟩ := mem_image.1 (hHG hy)
      exact ⟨p (ι z), ⟨ι z, hy, rfl⟩, by
        rw [hp z (L.down_closed hs (singleton_subset_iff.2 hz) (singleton_nonempty z))]⟩

/-- When $p \circ \iota$ fixes the vertices of $L$, the labelled faces of $L$ form an
interval-closed family. -/
theorem isIntervalClosedFamily_labelFaces (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    IsIntervalClosedFamily (labelFaces L hL ι) :=
  fun ρ hρ σ hσ τ h1 h2 => mem_labelFaces_of_subset hp hσ h2
    (Finset.Nonempty.mono h1 (by
      obtain ⟨s, hs, rfl⟩ := mem_labelFaces.1 hρ
      exact (L.nonempty_of_mem_faces hs).image ι))

/-- The affine simplex of a labelled face lies in the underlying space $|L|$. -/
theorem affineRealize_mem_space (hp : ∀ x ∈ L.vertices, p (ι x) = x) {G : Finset ℕ}
    (hG : G ∈ labelFaces L hL ι) {n : ℕ} (h : G.card = n + 1)
    (w : Convexity.StdSimplex ℝ (Fin (n + 1))) :
    affineRealize (p ∘ G.orderEmbOfFin h) w ∈ L.space := by
  classical
  exact L.convexHull_subset_space (image_mem_faces_of_mem_labelFaces hp hG)
    (convexHull_mono (by
      rintro _ ⟨j, rfl⟩
      simp only [Function.comp_apply, coe_image]
      exact Set.mem_image_of_mem p (G.orderEmbOfFin_mem h j))
      (affineRealize_mem_convexHull _ w))

end Labels

/-- **Affine simplex of a labelled face.** For a labelled face $G = \{g_0 < \dots < g_n\}$ of $L$,
when $p \circ \iota$ fixes the vertices of $L$, the continuous map from the standard $n$-simplex to
$|L|$ sending the barycentric weights $w$ to $\sum_j w_j\, p(g_j)$. -/
noncomputable def faceMap (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (ι : E → ℕ) (p : ℕ → E) (hp : ∀ x ∈ L.vertices, p (ι x) = x) {G : Finset ℕ}
    (hG : G ∈ labelFaces L hL ι) {n : ℕ} (h : G.card = n + 1) :
    C(Convexity.StdSimplex ℝ (Fin (n + 1)), L.space) :=
  ⟨fun w => ⟨affineRealize (p ∘ G.orderEmbOfFin h) w,
    affineRealize_mem_space hp hG h w⟩,
    (affineRealize _).continuous.subtype_mk _⟩

/-- The singular $n$-simplex of $|L|$ given by the affine simplex of an $(n+1)$-element labelled
face. -/
noncomputable def faceSimplex (L : Geometry.SimplicialComplex ℝ E) (hL : L.faces.Finite)
    (ι : E → ℕ) (p : ℕ → E) (hp : ∀ x ∈ L.vertices, p (ι x) = x) {G : Finset ℕ}
    (hG : G ∈ labelFaces L hL ι) {n : ℕ} (h : G.card = n + 1) :
    (TopCat.toSSet.obj (TopCat.of L.space)) _⦋n⦌ :=
  ((TopCat.of L.space).toSSetObjEquiv _).symm (faceMap L hL ι p hp hG h)

section ChainMap

variable {L : Geometry.SimplicialComplex ℝ E} {hL : L.faces.Finite} {ι : E → ℕ}
  {p : ℕ → E}

/-- The affine singular simplex of a labelled face, evaluated at a point of the standard simplex. -/
theorem coe_faceMap_apply (hp : ∀ x ∈ L.vertices, p (ι x) = x) {G : Finset ℕ}
    (hG : G ∈ labelFaces L hL ι) {n : ℕ} (h : G.card = n + 1) (w) :
    (faceMap L hL ι p hp hG h w : E) = affineRealize (p ∘ G.orderEmbOfFin h) w := rfl

/-- Skipping the $i$-th element of the increasing enumeration of $G$ enumerates $G$ with its
$i$-th smallest element removed. -/
private theorem orderEmbOfFin_comp_succAbove {G : Finset ℕ} {n : ℕ} (h : G.card = n + 2)
    (i : Fin (n + 2)) (h' : (G.erase (G.orderEmbOfFin h i)).card = n + 1) :
    (G.orderEmbOfFin h) ∘ i.succAbove = (G.erase (G.orderEmbOfFin h i)).orderEmbOfFin h' := by
  have := Finset.orderEmbOfFin_unique h' (f := (G.orderEmbOfFin h) ∘ i.succAbove) ?_ ?_
  · exact this
  · intro x
    refine mem_erase.2 ⟨?_, G.orderEmbOfFin_mem h _⟩
    exact fun e => Fin.succAbove_ne i x ((G.orderEmbOfFin h).injective e)
  · exact (G.orderEmbOfFin h).strictMono.comp (Fin.strictMono_succAbove i)

/-- The $i$-th face of the affine singular simplex of a labelled face $G$ is the affine singular
simplex of $G$ with its $i$-th smallest label removed. -/
theorem faceSimplex_δ (hp : ∀ x ∈ L.vertices, p (ι x) = x) {G : Finset ℕ}
    (hG : G ∈ labelFaces L hL ι) {n : ℕ} (h : G.card = n + 2) (i : Fin (n + 2))
    (hG' : G.erase (G.orderEmbOfFin h i) ∈ labelFaces L hL ι)
    (h' : (G.erase (G.orderEmbOfFin h i)).card = n + 1) :
    (TopCat.toSSet.obj (TopCat.of L.space)).δ i (faceSimplex L hL ι p hp hG h) =
      faceSimplex L hL ι p hp hG' h' := by
  simp only [faceSimplex]
  rw [SimplicialObject.δ, TopCat.toSSetObjEquiv_symm_naturality]
  congr 1
  ext w
  simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, coe_faceMap_apply]
  rw [← orderEmbOfFin_comp_succAbove h i h', ← Function.comp_assoc, affineRealize_comp_map]
  rfl

/-- The singular chain of $|L|$ (with rational coefficients) given by the affine simplex of a
labelled face. -/
noncomputable def faceVector (hp : ∀ x ∈ L.vertices, p (ι x) = x) {n : ℕ}
    (G : facesOfCard (labelFaces L hL ι) (n + 1)) :
    ((TopCat.toSSet.obj (TopCat.of L.space)).chainComplex (ModuleCat.of ℚ ℚ)).X n :=
  ((TopCat.toSSet.obj (TopCat.of L.space)).ιChainComplex (R := ModuleCat.of ℚ ℚ)
    (faceSimplex L hL ι p hp (mem_filter.1 G.2).1 (mem_filter.1 G.2).2)).hom (1 : ℚ)

/-- Exactly $i$ elements of $G$ lie below the $i$-th smallest element of $G$. -/
private theorem card_filter_lt_orderEmbOfFin {G : Finset ℕ} {k : ℕ} (h : G.card = k) (i : Fin k) :
    (G.filter (· < G.orderEmbOfFin h i)).card = i.val := by
  have : G.filter (· < G.orderEmbOfFin h i) = (univ.filter (· < i)).image (G.orderEmbOfFin h) := by
    ext w
    simp only [mem_filter, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨hw, hlt⟩
      rw [← image_orderEmbOfFin_univ G h] at hw
      obtain ⟨j, -, rfl⟩ := mem_image.1 hw
      exact ⟨j, (G.orderEmbOfFin h).lt_iff_lt.1 hlt, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      exact ⟨orderEmbOfFin_mem _ _ _, (G.orderEmbOfFin h).lt_iff_lt.2 hj⟩
  have h2 : univ.filter (· < i) = Finset.Iio i := by ext; simp
  rw [this, card_image_of_injective _ (G.orderEmbOfFin h).injective, h2, Fin.card_Iio]

/-- For a $(n+2)$-element member $G$ of $T$ all of whose codimension-one subsets lie in $T$,
$\sum_\tau b(\tau, G)\, f(\tau) = \sum_{i} (-1)^i f(G \setminus \{g_i\})$ over the $(n+1)$-element
members $\tau$, where $g_0 < \dots < g_{n+1}$ enumerate $G$ and $b$ is `boundaryCoeff`. -/
theorem sum_boundaryCoeff_smul {n : ℕ} {T : Finset (Finset ℕ)} {M : Type*} [AddCommGroup M]
    [Module ℚ M] (G : facesOfCard T (n + 2)) (f : Finset ℕ → M)
    (hmem : ∀ v ∈ G.1, G.1.erase v ∈ T) :
    ∑ τ : facesOfCard T (n + 1), boundaryCoeff τ.1 G.1 • f τ.1 =
      ∑ i : Fin (n + 2), ((-1 : ℚ) ^ i.val) •
        f (G.1.erase (G.1.orderEmbOfFin (mem_filter.1 G.2).2 i)) := by
  classical
  have hG := (mem_filter.1 G.2).2
  calc ∑ τ : facesOfCard T (n + 1), boundaryCoeff τ.1 G.1 • f τ.1
      = ∑ v ∈ G.1, ∑ τ : facesOfCard T (n + 1),
          if G.1.erase v = τ.1 then ((-1 : ℚ) ^ (G.1.filter (· < v)).card) • f τ.1 else 0 := by
        rw [sum_comm]
        refine sum_congr rfl fun τ _ => ?_
        rw [boundaryCoeff, sum_smul]
        refine sum_congr rfl fun v _ => ?_
        split_ifs <;> simp
    _ = ∑ v ∈ G.1, ((-1 : ℚ) ^ (G.1.filter (· < v)).card) • f (G.1.erase v) := by
        refine sum_congr rfl fun v hv => ?_
        have hmem' : G.1.erase v ∈ facesOfCard T (n + 1) :=
          mem_filter.2 ⟨hmem v hv, by rw [card_erase_of_mem hv, hG]; rfl⟩
        rw [Fintype.sum_eq_single ⟨_, hmem'⟩]
        · rw [ite_eq_left rfl]
        · intro τ hτ
          rw [ite_eq_right fun e => hτ (Subtype.ext e.symm)]
    _ = ∑ v ∈ univ.image (G.1.orderEmbOfFin hG),
          ((-1 : ℚ) ^ (G.1.filter (· < v)).card) • f (G.1.erase v) := by
        rw [image_orderEmbOfFin_univ]
    _ = _ := by
        rw [sum_image (fun x _ y _ e => (G.1.orderEmbOfFin hG).injective e)]
        refine sum_congr rfl fun i _ => ?_
        rw [card_filter_lt_orderEmbOfFin]

/-- Evaluating an integral combination of linear maps of rational vector spaces. -/
private theorem moduleCat_sum_zsmul_apply {A B : ModuleCat.{0} ℚ} {κ : Type} [Fintype κ]
    (f : κ → (A ⟶ B)) (c : κ → ℤ) (x : A) :
    ConcreteCategory.hom (∑ i, c i • f i) x = ∑ i, (c i : ℚ) • f i x := by
  change (∑ i, c i • f i).hom x = _
  simp [ModuleCat.hom_sum, LinearMap.sum_apply, Int.cast_smul_eq_zsmul]

/-- Removing one label from a labelled face with at least two labels gives a labelled face. -/
theorem erase_mem_labelFaces (hp : ∀ x ∈ L.vertices, p (ι x) = x) {n : ℕ}
    (G : facesOfCard (labelFaces L hL ι) (n + 2)) (v : ℕ) (hv : v ∈ G.1) :
    G.1.erase v ∈ labelFaces L hL ι := by
  refine mem_labelFaces_of_subset hp (mem_filter.1 G.2).1 (erase_subset _ _) ?_
  rw [← card_pos, card_erase_of_mem hv, (mem_filter.1 G.2).2]
  omega

/-- **Simplicial-to-singular comparison map.** For a geometric simplicial complex $L$ with finitely
many faces, a labelling $\iota$ and $p$ with $p(\iota(x)) = x$ on the vertices of $L$, the chain map
from the rational simplicial chain complex of the labelled faces of $L$ (vertices ordered by label)
to the rational singular chain complex of $|L|$, sending each labelled face to its affine singular
simplex with vertices in increasing label order. -/
noncomputable def faceChainMap (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    simplicialChainComplex (labelFaces L hL ι) (isIntervalClosedFamily_labelFaces hp) ⟶
      (TopCat.toSSet.obj (TopCat.of L.space)).chainComplex (ModuleCat.of ℚ ℚ) :=
  ChainComplex.ofHom
    (fun n => ModuleCat.ofHom
      (Fintype.linearCombination ℚ (faceVector (L := L) (hL := hL) hp (n := n))))
    fun n => by
      rw [simplicialChainComplex_d]
      ext1
      apply LinearMap.pi_ext'
      intro G
      apply LinearMap.ext_ring
      change (((TopCat.toSSet.obj (TopCat.of L.space)).chainComplex (ModuleCat.of ℚ ℚ)).d
          (n + 1) n).hom (Fintype.linearCombination ℚ (faceVector hp) (Pi.single G 1)) =
        Fintype.linearCombination ℚ (faceVector hp)
          (Matrix.toLin' (boundaryMatrix (labelFaces L hL ι) (n + 1)) (Pi.single G 1))
      rw [Fintype.linearCombination_apply_single, one_smul, faceVector, ← ModuleCat.comp_apply,
        SSet.ιChainComplex_d]
      simp only [Matrix.toLin'_apply, Matrix.mulVec_single_one, Fintype.linearCombination_apply,
        Matrix.col_apply, boundaryMatrix_apply]
      rw [moduleCat_sum_zsmul_apply]
      classical
      let f : Finset ℕ → ((TopCat.toSSet.obj (TopCat.of L.space)).chainComplex
          (ModuleCat.of ℚ ℚ)).X n :=
        fun τ => if h : τ ∈ facesOfCard (labelFaces L hL ι) (n + 1) then faceVector hp ⟨τ, h⟩
          else 0
      have hf : ∀ τ : facesOfCard (labelFaces L hL ι) (n + 1), faceVector hp τ = f τ.1 := by
        intro τ; simp only [f, dite_eq_left τ.2]
      simp only [hf]
      rw [sum_boundaryCoeff_smul G f (erase_mem_labelFaces hp G)]
      refine sum_congr rfl fun k _ => ?_
      have hk := orderEmbOfFin_mem G.1 (mem_filter.1 G.2).2 k
      have hmem : G.1.erase (G.1.orderEmbOfFin (mem_filter.1 G.2).2 k) ∈
          facesOfCard (labelFaces L hL ι) (n + 1) :=
        mem_filter.2 ⟨erase_mem_labelFaces hp G _ hk, by
          rw [card_erase_of_mem hk, (mem_filter.1 G.2).2]; rfl⟩
      simp only [f, dite_eq_left hmem, faceVector]
      rw [faceSimplex_δ hp _ _ k (mem_filter.1 hmem).1 (mem_filter.1 hmem).2]
      push_cast
      rfl

/-- Extending a basis vector by zero gives the basis vector of the same face. -/
theorem extendByZero_single {T₁ T : Finset (Finset ℕ)} (h : T₁ ⊆ T) (k : ℕ)
    (G : facesOfCard T₁ k) (c : ℚ) :
    extendByZero (T := T) k (Pi.single G c) = Pi.single (facesOfCardMap h k G) c := by
  classical
  funext τ
  rw [extendByZero_apply]
  split_ifs with hτ
  · by_cases e : τ = facesOfCardMap h k G
    · subst e
      simp [facesOfCardMap]
    · rw [Pi.single_eq_of_ne e, Pi.single_eq_of_ne]
      intro e'
      exact e (Subtype.ext (by simpa [facesOfCardMap] using congrArg Subtype.val e'))
  · rw [Pi.single_eq_of_ne]
    rintro rfl
    exact hτ (mem_filter.1 G.2).1

/-- The inclusion $|L'| \hookrightarrow |L|$ of the underlying space of a subcomplex. -/
noncomputable def spaceInclusion {L' L : Geometry.SimplicialComplex ℝ E} (h : L'.faces ⊆ L.faces) :
    TopCat.of L'.space ⟶ TopCat.of L.space :=
  TopCat.ofHom ⟨Set.inclusion (fun x hx => by
    obtain ⟨s, hs, hx⟩ := Geometry.SimplicialComplex.mem_space_iff.1 hx
    exact Geometry.SimplicialComplex.mem_space_iff.2 ⟨s, h hs, hx⟩),
    continuous_inclusion _⟩

/-- The vertices of a subcomplex are vertices of the complex. -/
theorem _root_.Geometry.SimplicialComplex.vertices_subset_of_faces_subset
    {L' L : Geometry.SimplicialComplex ℝ E} (h : L'.faces ⊆ L.faces) :
    L'.vertices ⊆ L.vertices := fun _ hx => h hx

/-- The labelled faces of a subcomplex are labelled faces of the complex. -/
theorem labelFaces_subset {L' L : Geometry.SimplicialComplex ℝ E} (h : L'.faces ⊆ L.faces)
    {hL' : L'.faces.Finite} {hL : L.faces.Finite} : labelFaces L' hL' ι ⊆ labelFaces L hL ι := by
  intro G hG
  obtain ⟨s, hs, rfl⟩ := mem_labelFaces.1 hG
  exact mem_labelFaces.2 ⟨s, h hs, rfl⟩

/-- The labelled faces of a subcomplex are a lower subfamily of the labelled faces of the complex,
when $p \circ \iota$ fixes the vertices of the complex. -/
theorem isLowerIn_labelFaces {L' L : Geometry.SimplicialComplex ℝ E} (h : L'.faces ⊆ L.faces)
    {hL' : L'.faces.Finite} {hL : L.faces.Finite} (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    IsLowerIn (labelFaces L' hL' ι) (labelFaces L hL ι) := by
  classical
  refine ⟨labelFaces_subset h, fun σ hσ τ hτ hτσ => ?_⟩
  obtain ⟨s, hs, rfl⟩ := mem_labelFaces.1 hσ
  obtain ⟨t, ht, rfl⟩ := mem_labelFaces.1 hτ
  refine mem_labelFaces.2 ⟨t, L'.down_closed hs ?_ (L.nonempty_of_mem_faces ht), rfl⟩
  rw [← image_eq_of_mem_labelFaces hp ht, ← image_eq_of_mem_labelFaces hp (h hs)]
  exact image_subset_image hτσ

/-- The affine simplex of a labelled face of a subcomplex, pushed into the complex, is the affine
simplex of the same labelled face of the complex. -/
theorem faceSimplex_spaceInclusion {L' L : Geometry.SimplicialComplex ℝ E}
    (h : L'.faces ⊆ L.faces) {hL' : L'.faces.Finite} {hL : L.faces.Finite}
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) {G : Finset ℕ} (hG : G ∈ labelFaces L' hL' ι) {n : ℕ}
    (hc : G.card = n + 1) :
    (TopCat.toSSet.map (spaceInclusion h)).app _
        (faceSimplex L' hL' ι p (fun x hx => hp x
            (Geometry.SimplicialComplex.vertices_subset_of_faces_subset h hx)) hG hc) =
      faceSimplex L hL ι p hp (labelFaces_subset h hG) hc := by
  apply ((TopCat.of L.space).toSSetObjEquiv _).injective
  ext w
  rfl

/-- **Naturality of the comparison map.** For a subcomplex $L' \le L$, extending simplicial
chains of $L'$ to $L$ and then mapping to singular chains of $|L|$ equals mapping to singular
chains of $|L'|$ and then pushing forward along $|L'| \hookrightarrow |L|$. -/
theorem faceChainMap_naturality {L' L : Geometry.SimplicialComplex ℝ E}
    (h : L'.faces ⊆ L.faces) {hL' : L'.faces.Finite} {hL : L.faces.Finite}
    (hp : ∀ x ∈ L.vertices, p (ι x) = x) :
    simplicialInclusion (isLowerIn_labelFaces h hp) (isIntervalClosedFamily_labelFaces hp) ≫
        faceChainMap (L := L) (hL := hL) hp =
      faceChainMap (L := L') (hL := hL') (fun x hx => hp x
          (Geometry.SimplicialComplex.vertices_subset_of_faces_subset h hx)) ≫
        SSet.chainComplexMap (TopCat.toSSet.map (spaceInclusion h)) (ModuleCat.of ℚ ℚ) := by
  ext n : 1
  ext1
  apply LinearMap.pi_ext'
  intro G
  apply LinearMap.ext_ring
  change Fintype.linearCombination ℚ (faceVector hp) (extendByZero (n + 1) (Pi.single G 1)) =
    ((SSet.chainComplexMap (TopCat.toSSet.map (spaceInclusion h)) (ModuleCat.of ℚ ℚ)).f n).hom
      (Fintype.linearCombination ℚ (faceVector _) (Pi.single G 1))
  rw [Fintype.linearCombination_apply_single, one_smul, faceVector, ← ModuleCat.comp_apply,
    SSet.ι_chainComplexMap_f, faceSimplex_spaceInclusion (hL := hL) h hp]
  rw [extendByZero_single (labelFaces_subset (hL' := hL') (hL := hL) h),
    Fintype.linearCombination_apply_single, one_smul]
  rfl

end ChainMap

end MathlibExt.AlgebraicTopology.SimplicialComplex
