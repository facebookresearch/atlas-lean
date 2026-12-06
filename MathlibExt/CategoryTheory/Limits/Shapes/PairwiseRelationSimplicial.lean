/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Simplicial objects of pairwise-related tuples

For an arrow `r : E ⟶ X ⨯ X`, the degree-`n` object is the pullback imposing the
relation on every strictly increasing pair of indices in a tuple of `n + 1` vertices.
A map into this pullback gives a vertex tuple and a compatible witness for each pair.
When `r` is monic, the witnesses are unique and can instead be required to exist.
A lift of the diagonal makes repeated indices legal, giving a simplicial object.
The ordered pairs and monotone reindexings require neither symmetry nor transitivity.
-/

@[expose] public section

noncomputable section

open scoped Simplicial

namespace CategoryTheory.Limits.PairwiseRelation

/-- The strictly increasing pairs of vertex indices in degree `n`. -/
abbrev Edge (n : ℕ) := { e : Fin (n + 1) × Fin (n + 1) // e.1 < e.2 }

variable {C : Type*} [Category C]

section Products

variable (X : C) {E : C} [HasBinaryProduct X X] (n : ℕ)
  [HasProduct (fun _ : Fin (n + 1) ↦ X)] [HasProduct (fun _ : Edge n ↦ X ⨯ X)]

/-- Send a tuple of `n + 1` vertices to its ordered endpoint pairs. -/
def incidence : (∏ᶜ fun _ : Fin (n + 1) ↦ X) ⟶ (∏ᶜ fun _ : Edge n ↦ X ⨯ X) :=
  Pi.lift fun e ↦ prod.lift (Pi.π _ e.1.1) (Pi.π _ e.1.2)

variable {X} in
/-- Apply the relation arrow in every edge component. -/
def relationProduct (r : E ⟶ X ⨯ X) [HasProduct (fun _ : Edge n ↦ E)] :
    (∏ᶜ fun _ : Edge n ↦ E) ⟶ (∏ᶜ fun _ : Edge n ↦ X ⨯ X) :=
  Pi.map fun _ ↦ r

end Products

variable {X E : C} [HasBinaryProduct X X] (r : E ⟶ X ⨯ X)

section Degree

variable (n : ℕ) [HasProduct (fun _ : Fin (n + 1) ↦ X)]
  [HasProduct (fun _ : Edge n ↦ E)] [HasProduct (fun _ : Edge n ↦ X ⨯ X)]
  [HasPullback (incidence X n) (relationProduct n r)]

/-- The pullback imposing the relation on all strictly increasing pairs of vertex indices
in degree `n`. -/
abbrev Tuple : C := pullback (incidence X n) (relationProduct n r)

/-- The vertex projection at the given index. -/
def vertex (j : Fin (n + 1)) : Tuple r n ⟶ X :=
  pullback.fst (incidence X n) (relationProduct n r) ≫ Pi.π _ j

/-- The relation witness projection for a strictly increasing pair of indices. -/
def edge (e : Edge n) : Tuple r n ⟶ E :=
  pullback.snd (incidence X n) (relationProduct n r) ≫ Pi.π _ e

/-- Each universal edge maps under the relation arrow to the pair of its projected vertices. -/
@[reassoc] theorem edge_comm (e : Edge n) :
    edge r n e ≫ r = prod.lift (vertex r n e.1.1) (vertex r n e.1.2) := by
  have h := pullback.condition_assoc (f := incidence X n) (g := relationProduct n r)
    (Pi.π (fun _ : Edge n ↦ X ⨯ X) e)
  have hr : relationProduct n r ≫ Pi.π (fun _ : Edge n ↦ X ⨯ X) e = Pi.π _ e ≫ r :=
    Pi.map_π (fun _ : Edge n ↦ r) e
  have hi : incidence X n ≫ Pi.π (fun _ : Edge n ↦ X ⨯ X) e =
      prod.lift (Pi.π _ e.1.1) (Pi.π _ e.1.2) := Pi.lift_comp_π _ e
  rw [hr, hi, prod.comp_lift] at h
  rw [edge, Category.assoc]
  exact h.symm

variable {T : C}

/-- A vertex tuple and one compatible relation witness for every strictly increasing pair
of vertex indices induce a map into the degree-`n` pullback. -/
def lift (vertices : Fin (n + 1) → (T ⟶ X)) (edges : Edge n → (T ⟶ E))
    (h : ∀ e, edges e ≫ r = prod.lift (vertices e.1.1) (vertices e.1.2)) : T ⟶ Tuple r n := by
  refine pullback.lift (Pi.lift vertices) (Pi.lift edges) ?_
  apply Pi.hom_ext
  intro e
  simpa only [Category.assoc, incidence, relationProduct, Pi.map_π,
    Pi.lift_comp_π, Pi.lift_comp_π_assoc, prod.comp_lift] using (h e).symm

/-- The `j`th vertex projection of the lift recovers the prescribed vertex map. -/
@[reassoc (attr := simp)] theorem lift_vertex
    (vertices : Fin (n + 1) → (T ⟶ X)) (edges : Edge n → (T ⟶ E))
    (h : ∀ e, edges e ≫ r = prod.lift (vertices e.1.1) (vertices e.1.2)) (j : Fin (n + 1)) :
    lift r n vertices edges h ≫ vertex r n j = vertices j := by
  rw [lift, vertex, pullback.lift_fst_assoc, Pi.lift_comp_π]

/-- The edge projection of the lift at an increasing pair recovers its prescribed
relation witness. -/
@[reassoc (attr := simp)] theorem lift_edge
    (vertices : Fin (n + 1) → (T ⟶ X)) (edges : Edge n → (T ⟶ E))
    (h : ∀ e, edges e ≫ r = prod.lift (vertices e.1.1) (vertices e.1.2)) (e : Edge n) :
    lift r n vertices edges h ≫ edge r n e = edges e := by
  rw [lift, edge, pullback.lift_snd_assoc, Pi.lift_comp_π]

/-- Both families of projections determine any map into the tuple pullback, even if the
relation arrow is not monic. -/
theorem hom_ext_of_edges {f g : T ⟶ Tuple r n}
    (hv : ∀ j, f ≫ vertex r n j = g ≫ vertex r n j)
    (he : ∀ e, f ≫ edge r n e = g ≫ edge r n e) : f = g := by
  apply pullback.hom_ext <;> apply Pi.hom_ext
  · intro j
    simpa only [vertex, Category.assoc] using hv j
  · intro e
    simpa only [edge, Category.assoc] using he e

/-- For a monic relation arrow, only the vertex projections are needed to determine a map
into the tuple pullback. -/
theorem hom_ext [Mono r] {f g : T ⟶ Tuple r n}
    (hv : ∀ j, f ≫ vertex r n j = g ≫ vertex r n j) : f = g := by
  apply hom_ext_of_edges r n hv
  intro e
  apply (cancel_mono r).mp
  simp only [Category.assoc, edge_comm, prod.comp_lift, hv]

/-- A simplex parametrized by `T` is precisely a tuple of `n + 1` maps `T ⟶ X` for which
all the strictly increasing pairs factor through the monic relation arrow. The forward map
reads the vertex projections; the inverse is the pullback lift of the vertex and edge data. -/
def homEquiv [Mono r] : (T ⟶ Tuple r n) ≃
    { v : Fin (n + 1) → (T ⟶ X) //
      ∀ e : Edge n, ∃ a : T ⟶ E, a ≫ r = prod.lift (v e.1.1) (v e.1.2) } where
  toFun f := ⟨fun j ↦ f ≫ vertex r n j, fun e ↦
    ⟨f ≫ edge r n e, by rw [Category.assoc, edge_comm, prod.comp_lift]⟩⟩
  invFun v := lift r n v.1 (fun e ↦ (v.2 e).choose) (fun e ↦ (v.2 e).choose_spec)
  left_inv f := hom_ext r n fun j ↦ lift_vertex r n _ _ _ j
  right_inv v := Subtype.ext (funext fun j ↦ lift_vertex r n _ _ _ j)

/-- For a monic relation arrow, the `j`th vertex classified by `f` is `f` followed by the
`j`th vertex projection. -/
@[simp] theorem homEquiv_apply [Mono r] (f : T ⟶ Tuple r n) (j : Fin (n + 1)) :
    (homEquiv r n f).val j = f ≫ vertex r n j := rfl

/-- Restricting the parameter object precomposes every vertex map in the classifier. -/
theorem homEquiv_comp_apply [Mono r] {S : C} (g : S ⟶ T) (f : T ⟶ Tuple r n)
    (j : Fin (n + 1)) : (homEquiv r n (g ≫ f)).val j = g ≫ (homEquiv r n f).val j := by
  simp only [homEquiv_apply, Category.assoc]

end Degree

section Zero

variable [HasProduct (fun _ : Fin (0 + 1) ↦ X)]
  [HasProduct (fun _ : Edge 0 ↦ E)] [HasProduct (fun _ : Edge 0 ↦ X ⨯ X)]
  [HasPullback (incidence X 0) (relationProduct 0 r)]

/-- A degree-zero tuple has no strictly increasing pair of indices. -/
theorem edgeZeroIsEmpty : IsEmpty (Edge 0) :=
  ⟨fun e ↦ (ne_of_lt e.2) ((Fin.eq_zero e.1.1).trans (Fin.eq_zero e.1.2).symm)⟩

/-- The degree-zero tuple object is isomorphic to `X` by the unique vertex projection.
There are no edge conditions in this degree. -/
def zeroIso : Tuple r 0 ≅ X where
  hom := vertex r 0 0
  inv := lift r 0 (fun _ ↦ 𝟙 X) (fun e ↦ (edgeZeroIsEmpty.false e).elim)
    (fun e ↦ (edgeZeroIsEmpty.false e).elim)
  hom_inv_id := by
    apply hom_ext_of_edges r 0
    · intro j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      simp
    · intro e
      exact (edgeZeroIsEmpty.false e).elim
  inv_hom_id := lift_vertex r 0 _ _ _ 0

end Zero

section Simplicial

variable [∀ n, HasProduct (fun _ : Fin (n + 1) ↦ X)]
  [∀ n, HasProduct (fun _ : Edge n ↦ E)] [∀ n, HasProduct (fun _ : Edge n ↦ X ⨯ X)]
  [∀ n, HasPullback (incidence X n) (relationProduct n r)]
  (diagonal : X ⟶ E) (hDiagonal : diagonal ≫ r = prod.lift (𝟙 X) (𝟙 X))

/-- For a simplex morphism, a distinct image pair uses its edge projection and a repeated
image index uses the specified diagonal witness. -/
def reindexedEdge {K L : SimplexCategory} (θ : K ⟶ L) (e : Edge K.len) :
    Tuple r L.len ⟶ E :=
  if h : θ.toOrderHom e.1.1 < θ.toOrderHom e.1.2 then
    edge r L.len ⟨(θ.toOrderHom e.1.1, θ.toOrderHom e.1.2), h⟩
  else vertex r L.len (θ.toOrderHom e.1.1) ≫ diagonal

/-- Pull a tuple back along any simplex morphism. Each edge restricting to a repeated
index uses the specified diagonal witness for the relation. -/
def reindex {K L : SimplexCategory} (θ : K ⟶ L) : Tuple r L.len ⟶ Tuple r K.len :=
  lift r K.len (fun j ↦ vertex r L.len (θ.toOrderHom j)) (reindexedEdge r diagonal θ)
    fun e ↦ by
      unfold reindexedEdge
      split
      · exact edge_comm r L.len _
      · rename_i h
        have heq := le_antisymm (θ.toOrderHom.monotone e.2.le) (le_of_not_gt h)
        rw [Category.assoc, hDiagonal, prod.comp_lift, Category.comp_id, ← heq]

/-- Pullback along a simplex morphism selects the vertex at the image index. -/
@[reassoc (attr := simp)] theorem reindex_vertex {K L : SimplexCategory} (θ : K ⟶ L)
    (j : Fin (K.len + 1)) :
    reindex r diagonal hDiagonal θ ≫ vertex r K.len j = vertex r L.len (θ.toOrderHom j) :=
  lift_vertex r K.len _ _ _ j

/-- An edge whose image indices are distinct is pulled back from the corresponding edge. -/
@[reassoc] theorem reindex_edge_of_lt {K L : SimplexCategory} (θ : K ⟶ L) (e : Edge K.len)
    (h : θ.toOrderHom e.1.1 < θ.toOrderHom e.1.2) :
    reindex r diagonal hDiagonal θ ≫ edge r K.len e =
      edge r L.len ⟨(θ.toOrderHom e.1.1, θ.toOrderHom e.1.2), h⟩ := by
  rw [reindex, lift_edge, reindexedEdge, dite_eq_left h]

/-- An edge whose image indices coincide uses the diagonal witness at that vertex. -/
@[reassoc] theorem reindex_edge_of_eq {K L : SimplexCategory} (θ : K ⟶ L) (e : Edge K.len)
    (h : θ.toOrderHom e.1.1 = θ.toOrderHom e.1.2) :
    reindex r diagonal hDiagonal θ ≫ edge r K.len e =
      vertex r L.len (θ.toOrderHom e.1.1) ≫ diagonal := by
  rw [reindex, lift_edge, reindexedEdge, dite_eq_right (not_lt_of_ge h.ge)]

/-- Restriction along the identity simplex map is the identity on vertices and edge witnesses,
and hence on the tuple object. -/
@[simp] theorem reindex_id (K : SimplexCategory) :
    reindex r diagonal hDiagonal (𝟙 K) = 𝟙 (Tuple r K.len) := by
  apply hom_ext_of_edges r K.len
  · intro j
    simp
  · intro e
    have h : (𝟙 K : K ⟶ K).toOrderHom e.1.1 < (𝟙 K : K ⟶ K).toOrderHom e.1.2 := e.2
    rw [reindex_edge_of_lt r diagonal hDiagonal (𝟙 K) e h, Category.id_comp]
    rfl

/-- Restriction along a composite is the composite of the restrictions in reverse order. -/
theorem reindex_comp {K L M : SimplexCategory} (θ : K ⟶ L) (φ : L ⟶ M) :
    reindex r diagonal hDiagonal (θ ≫ φ) =
      reindex r diagonal hDiagonal φ ≫ reindex r diagonal hDiagonal θ := by
  apply hom_ext_of_edges r K.len
  · intro j
    simp only [Category.assoc, reindex_vertex, SimplexCategory.comp_toOrderHom,
      OrderHom.comp_coe, Function.comp_apply]
  · intro e
    have hθle := θ.toOrderHom.monotone e.2.le
    rw [Category.assoc]
    rcases hθle.eq_or_lt with hθ | hθ
    · have h : (θ ≫ φ).toOrderHom e.1.1 = (θ ≫ φ).toOrderHom e.1.2 :=
        congrArg φ.toOrderHom hθ
      rw [reindex_edge_of_eq r diagonal hDiagonal (θ ≫ φ) e h,
        reindex_edge_of_eq r diagonal hDiagonal θ e hθ, reindex_vertex_assoc]
      rfl
    · let e' : Edge L.len := ⟨(θ.toOrderHom e.1.1, θ.toOrderHom e.1.2), hθ⟩
      rw [reindex_edge_of_lt r diagonal hDiagonal θ e hθ]
      rcases (φ.toOrderHom.monotone hθ.le).eq_or_lt with hφ | hφ
      · have h : (θ ≫ φ).toOrderHom e.1.1 = (θ ≫ φ).toOrderHom e.1.2 := hφ
        rw [reindex_edge_of_eq r diagonal hDiagonal (θ ≫ φ) e h,
          reindex_edge_of_eq r diagonal hDiagonal φ e' hφ]
        rfl
      · have h : (θ ≫ φ).toOrderHom e.1.1 < (θ ≫ φ).toOrderHom e.1.2 := hφ
        rw [reindex_edge_of_lt r diagonal hDiagonal (θ ≫ φ) e h,
          reindex_edge_of_lt r diagonal hDiagonal φ e' hφ]
        rfl

/-- For a monic relation arrow, the classifier of a reindexed simplex is the original
vertex tuple restricted along the underlying monotone map. -/
theorem homEquiv_reindex_apply [Mono r] {K L : SimplexCategory} (θ : K ⟶ L) {T : C}
    (f : T ⟶ Tuple r L.len) (j : Fin (K.len + 1)) :
    (homEquiv r K.len (f ≫ reindex r diagonal hDiagonal θ)).val j =
      (homEquiv r L.len f).val (θ.toOrderHom j) := by
  simp only [homEquiv_apply, Category.assoc, reindex_vertex]

/-- The simplicial object of ordered tuples with edge witnesses for an arrow into `X ⨯ X`
and a specified diagonal lift. Faces delete vertices and degeneracies repeat vertices.
The relation arrow need not be monic. -/
def simplicial : SimplicialObject C where
  obj K := Tuple r K.unop.len
  map θ := reindex r diagonal hDiagonal θ.unop
  map_id K := reindex_id r diagonal hDiagonal K.unop
  map_comp θ φ := reindex_comp r diagonal hDiagonal φ.unop θ.unop

/-- The `i`th face skips index `i` in the underlying tuple. -/
@[reassoc (attr := simp)] theorem face_vertex {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1)) :
    (simplicial r diagonal hDiagonal).δ i ≫ vertex r n j =
      vertex r (n + 1) (i.succAbove j) :=
  reindex_vertex r diagonal hDiagonal (SimplexCategory.δ i) j

/-- The `i`th degeneracy repeats index `i` in the underlying tuple. -/
@[reassoc (attr := simp)] theorem degeneracy_vertex {n : ℕ} (i : Fin (n + 1)) (j : Fin (n + 2)) :
    (simplicial r diagonal hDiagonal).σ i ≫ vertex r (n + 1) j =
      vertex r n (i.predAbove j) :=
  reindex_vertex r diagonal hDiagonal (SimplexCategory.σ i) j

end Simplicial

section Reflexive

variable {p q : E ⟶ X}

/-- Jointly monic endpoints give a monomorphism into the chosen binary product. -/
theorem mono_prodLift (h : JointlyMono₂ p q) : Mono (prod.lift p q) := by
  constructor
  intro T f g hfg
  apply h.right_cancellation f g
  · simpa only [Category.assoc, prod.lift_fst] using
      congrArg (fun k : T ⟶ X ⨯ X ↦ k ≫ prod.fst) hfg
  · simpa only [Category.assoc, prod.lift_snd] using
      congrArg (fun k : T ⟶ X ⨯ X ↦ k ≫ prod.snd) hfg

variable [∀ n, HasProduct (fun _ : Fin (n + 1) ↦ X)]
  [∀ n, HasProduct (fun _ : Edge n ↦ E)] [∀ n, HasProduct (fun _ : Edge n ↦ X ⨯ X)]
  [∀ n, HasPullback (incidence X n) (relationProduct n (prod.lift p q))]

/-- The simplicial object associated to a `ReflexiveRelation` uses the paired endpoint
map as its relation arrow and the reflexivity section for repeated vertices. -/
def simplicialOfReflexiveRelation (rel : ReflexiveRelation p q) : SimplicialObject C :=
  simplicial (prod.lift p q) rel.r
    (by rw [prod.comp_lift, rel.reflexivity₁, rel.reflexivity₂])

end Reflexive

end CategoryTheory.Limits.PairwiseRelation
