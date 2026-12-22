/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.TopologicalSimplex
public import Mathlib.Topology.Homotopy.Basic
public import Mathlib.Topology.CompactOpen
public import Mathlib.Tactic

/-! # Sliding a tetrahedron onto two faces after edge identifications -/
public noncomputable section

open Set Function Convexity Topology ContinuousMap
namespace TetrahedronPairs
local notation "I" => unitInterval
local notation "Square" => unitInterval × unitInterval
local notation "Tetra" => Convexity.StdSimplex ℝ (Fin 4)
/-- **The four ordered edge pairings of the tetrahedron.** Each names a pair of edge
identifications of the standard tetrahedron on the vertices `0, 1, 2, 3`, by the surface
it produces: the Klein bottle, the torus, the sphere and the real projective plane. -/
inductive Pattern
  | klein
  | torus
  | sphere
  | plane
  deriving DecidableEq

namespace Pattern
/-- **The vertex relabelling of a pattern.** It is the transposition of `2` and `3` for the
Klein and torus pairings, and of `1` and `2` for the sphere and plane pairings. The
relabelled weight of index `i` is the barycentric weight at vertex `cycleOrder i`. -/
@[expose]
def cycleOrder : Pattern → Equiv.Perm (Fin 4)
  | .klein | .torus => Equiv.swap 2 3
  | .sphere | .plane => Equiv.swap 1 2

private def coord (K : Pattern) (x : Tetra) (i : Fin 4) : ℝ :=
  x.weights (K.cycleOrder i)

private lemma sum_coord (K : Pattern) (x : Tetra) :
    coord K x 0 + coord K x 1 + coord K x 2 + coord K x 3 = 1 := by
  have eq := Equiv.sum_comp K.cycleOrder (fun i ↦ x.weights i)
  rw [x.total_of_fintype, Fin.sum_univ_four] at eq; exact eq

private lemma pos (K : Pattern) (x : Tetra) (i : Fin 4) : 0 ≤ coord K x i :=
  StdSimplex.weights_nonneg _

private def mk (K : Pattern) (f : Fin 4 → ℝ) (h : ∀ i, 0 ≤ f i)
    (one : ∑ i, f i = 1) : Tetra where
  weights := Finsupp.equivFunOnFinite.symm (fun i ↦ f (K.cycleOrder.symm i))
  nonneg := fun i ↦ h _
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact (Equiv.sum_comp K.cycleOrder.symm f).trans one

private lemma at_mk (K : Pattern) (f : Fin 4 → ℝ) (h one) (i : Fin 4) :
    coord K (mk K f h one) i = f i := by
  change f (K.cycleOrder.symm (K.cycleOrder i)) = _
  rw [K.cycleOrder.symm_apply_apply]

private lemma ext_coord (K : Pattern) {x y : Tetra}
    (h : ∀ i, coord K x i = coord K y i) : x = y := by
  apply StdSimplex.ext; ext i
  obtain ⟨i, rfl⟩ := K.cycleOrder.surjective i; exact h i

private lemma cc {Z : Type} [TopologicalSpace Z] (K : Pattern) (f : Z → Tetra)
    (h : ∀ i, Continuous (fun x ↦ coord K (f x) i)) : Continuous f := by
  apply (StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin 4)).continuous_iff.mpr
  apply continuous_pi; intro i; obtain ⟨i, rfl⟩ := K.cycleOrder.surjective i
  exact h i

/-- **Flattening the tetrahedron onto the unit square.** With relabelled barycentric weights
$w_0, w_1, w_2, w_3$, it sends a point to $(w_1 + w_2, w_2 + w_3)$. -/
def flatten (K : Pattern) : C(Tetra, Square) := by
  let f (x : Tetra) : Square :=
    (⟨coord K x 1 + coord K x 2, add_nonneg (pos ..) (pos ..), by
        linarith [sum_coord K x, pos K x 0, pos K x 3]⟩,
      ⟨coord K x 2 + coord K x 3, add_nonneg (pos ..) (pos ..), by
        linarith [sum_coord K x, pos K x 0, pos K x 1]⟩)
  exact
    ⟨f, by
      apply Continuous.prodMk <;> apply Continuous.subtype_mk <;>
        exact
          (StdSimplex.continuous_weights_apply ℝ _).add
            (StdSimplex.continuous_weights_apply ℝ _)⟩

-- The square is cut on its descending diagonal. This is the surviving C weight.
private def roof (q : Square) : ℝ :=
  max 0 (q.1.val + q.2.val - 1)

private def params (q : Square) : Fin 4 → ℝ :=
  ![1 - q.1.val - q.2.val + roof q, q.1.val - roof q, roof q, q.2.val - roof q]

private lemma bounds (q : Square) : ∀ i, 0 ≤ params q i := by
  intro i
  have a := q.1.property.1
  have b := q.1.property.2; have c := q.2.property.1; have d := q.2.property.2
  fin_cases i <;> simp [params, roof] <;> grind [le_max_right, le_max_left]

private lemma sums (q : Square) : ∑ i, params q i = 1 := by
  rw [Fin.sum_univ_four]
  simp [params]; ring

/-- **The two faces as a section of `flatten`.** It sends $(s, t)$ to the point with relabelled
weights $(1 - s - t + c, s - c, c, t - c)$, where $c = \max(0, s + t - 1)$. This point lies
on the face opposite relabelled vertex `2` when $s + t \le 1$, and on the face opposite
relabelled vertex `0` otherwise. -/
def facePoint (K : Pattern) : C(Square, Tetra) :=
  ⟨fun q ↦ mk K (params q) (bounds q) (sums q), by
    apply cc K; intro i
    simp only [at_mk]; fin_cases i <;> fun_prop [params, roof]⟩

private lemma skin_coord (K : Pattern) (q : Square) (i : Fin 4) :
    coord K (facePoint K q) i = params q i :=
  at_mk K _ (bounds q) (sums q) i

lemma flatten_coords (K : Pattern) (x : Tetra) :
    (K.flatten x).1.val = x.weights (K.cycleOrder 1) + x.weights (K.cycleOrder 2) ∧
      (K.flatten x).2.val =
        x.weights (K.cycleOrder 2) + x.weights (K.cycleOrder 3) :=
  ⟨rfl, rfl⟩

lemma face_weights (K : Pattern) (q : Square) (i : Fin 4) :
    (K.facePoint q).weights (K.cycleOrder i) =
      let c := max 0 (q.1.val + q.2.val - 1)
      ![1 - q.1.val - q.2.val + c, q.1.val - c, c, q.2.val - c] i :=
  skin_coord K q i

private lemma flat_skin (K : Pattern) (q : Square) : K.flatten (facePoint K q) = q := by
  apply Prod.ext <;> apply Subtype.ext
  · change coord K (facePoint K q) 1 + coord K (facePoint K q) 2 = q.1.val
    rw [skin_coord, skin_coord]; simp [params]
  · change coord K (facePoint K q) 2 + coord K (facePoint K q) 3 = q.2.val
    rw [skin_coord, skin_coord]; simp [params]

/-- **The barycentric slide onto the two faces.** At time $t$ it sends $x$ to the point whose
barycentric weights are $(1 - t)$ times those of $x$ plus $t$ times those of
`facePoint K (flatten K x)`: the straight-line homotopy from the identity to
`facePoint K ∘ flatten K`. -/
def slide (K : Pattern) : C(I × Tetra, Tetra) := by
  let f (p : I × Tetra) (i : Fin 4) : ℝ :=
    (1 - p.1.val) * coord K p.2 i + p.1.val * coord K (facePoint K (K.flatten p.2)) i
  have nonneg (p : I × Tetra) (i : Fin 4) : 0 ≤ f p i :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr p.1.property.2) (pos ..))
      (mul_nonneg p.1.property.1 (pos ..))
  have one (p : I × Tetra) : ∑ i, f p i = 1 := by
    unfold f
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    simp [coord, Equiv.sum_comp]
  refine ⟨fun p ↦ mk K (f p) (nonneg p) (one p), ?_⟩; apply cc K; intro i
  simp only [at_mk]; unfold f coord; fun_prop

private lemma slide_coord (K : Pattern) (t : I) (x : Tetra) (i : Fin 4) :
    coord K (slide K (t, x)) i =
      (1 - t.val) * coord K x i + t.val * coord K (facePoint K (K.flatten x)) i :=
  at_mk ..

lemma slide_weights (K : Pattern) (t : I) (x : Tetra) (j : Fin 4) :
    (K.slide (t, x)).weights j =
      (1 - t.val) * x.weights j + t.val * (K.facePoint (K.flatten x)).weights j :=
  by obtain ⟨i, rfl⟩ := K.cycleOrder.surjective j; exact slide_coord K t x i

private lemma slide0 (K : Pattern) (x : Tetra) : slide K (0, x) = x := by
  apply ext_coord K; intro i; rw [slide_coord]; simp

private lemma slide1 (K : Pattern) (x : Tetra) :
    slide K (1, x) = facePoint K (K.flatten x) := by
  apply ext_coord K; intro i
  rw [slide_coord]; simp

private lemma slide_skin (K : Pattern) (t : I) (q : Square) :
    slide K (t, facePoint K q) = facePoint K q := by
  apply ext_coord K; intro i
  rw [slide_coord, flat_skin]; ring

/-- **A barycentric slide transfers weight from opposite tetrahedron vertices.**

Write the weights in cyclic square order as $(a,b,c,d)$. At time $t$ the slide subtracts
$t\min(a,c)$ from both $a$ and $c$ and adds the same amount to both $b$ and $d$. Thus at
time one at least one of the first and third weights vanishes; any point already satisfying
this condition stays fixed throughout.

Source: Derived here for the surface construction posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Cambridge University Press
(2002), online edition, §2.1, Exercise 2, printed p. 131 (not read; unverified); the online
edition's date could not be verified. -/
lemma slide_delta (K : Pattern) (t : I) (x : Tetra) :
    let a := x.weights (K.cycleOrder 0)
    let b := x.weights (K.cycleOrder 1)
    let c := x.weights (K.cycleOrder 2)
    let d := x.weights (K.cycleOrder 3)
    let m := t.val * min a c
    ∀ i : Fin 4,
      (K.slide (t, x)).weights (K.cycleOrder i) = ![a - m, b + m, c - m, d + m] i := by
  dsimp only; have sum := sum_coord K x
  have roof_eq :
    roof (K.flatten x) = coord K x 2 - min (coord K x 0) (coord K x 2) := by
    change max 0 ((coord K x 1 + coord K x 2) + (coord K x 2 + coord K x 3) - 1) = _
    rcases le_total (coord K x 0) (coord K x 2) with h | h
    · rw [min_eq_left h, max_eq_right (by linarith)]; linarith
    · rw [min_eq_right h, max_eq_left (by linarith)]; ring
  have u : (K.flatten x).1.val = coord K x 1 + coord K x 2 := rfl
  have v : (K.flatten x).2.val = coord K x 2 + coord K x 3 := rfl
  intro i
  change
    coord K (K.slide (t, x)) i =
      ![coord K x 0 - t.val * min (coord K x 0) (coord K x 2),
          coord K x 1 + t.val * min (coord K x 0) (coord K x 2),
          coord K x 2 - t.val * min (coord K x 0) (coord K x 2),
          coord K x 3 + t.val * min (coord K x 0) (coord K x 2)]
        i
  rw [slide_coord, skin_coord]
  fin_cases i <;> simp [params, roof_eq, u, v] <;> ring_nf
  linear_combination -t.val * sum

-- The ordered edge labels below refer to the original vertices 0, 1, 2, 3.
/-- **The first edge of each identification.** For `b`, `leftPair K b` is the ordered edge,
named by its two original vertices, that pattern `K` glues to `rightPair K b`. -/
@[expose]
def leftPair : Pattern → Bool → Fin 4 × Fin 4
  | .klein, false | .torus, false => (0, 1)
  | .klein, true | .torus, true => (0, 2)
  | .sphere, false | .plane, false => (0, 2)
  | .sphere, true | .plane, true => (0, 3)

/-- **The second edge of each identification.** For `b`, `rightPair K b` is the ordered edge
that pattern `K` glues to `leftPair K b`, matching parameters in increasing order. -/
@[expose]
def rightPair : Pattern → Bool → Fin 4 × Fin 4
  | .klein, false => (1, 3)
  | .klein, true => (2, 3)
  | .torus, false => (2, 3)
  | .torus, true => (1, 3)
  | .sphere, false => (1, 2)
  | .sphere, true => (1, 3)
  | .plane, false => (1, 3)
  | .plane, true => (1, 2)

/-- **The point at parameter `t` on the edge from `a` to `b`.** Its barycentric weights are
$1 - t$ at `a` and $t$ at `b` (adding up when `a = b`). -/
def edge (a b : Fin 4) (t : I) : Tetra where
  weights := Finsupp.single a (1 - t.val) + Finsupp.single b t.val
  nonneg := by
    intro j
    change (0 : ℝ) ≤ (Finsupp.single a (1 - t.val) + Finsupp.single b t.val) j
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> linarith [t.property.1, t.property.2]
  total := by rw [Finsupp.sum_fintype _ _ (by simp)]; simp [Finset.sum_add_distrib]

lemma edge_weights (a b j : Fin 4) (t : I) :
    (edge a b t).weights j =
      (if j = a then 1 - t.val else 0) + (if j = b then t.val else 0) := by
  change (Finsupp.single a (1 - t.val) + Finsupp.single b t.val) j = _
  simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> grind

/-- **A point of the left or bottom side of the square:** $(0, t)$ for `true` and $(t, 0)$ for
`false`. -/
@[expose]
def fromSide (b : Bool) (t : I) : Square :=
  if b then (0, t) else (t, 0)

/-- **The point of the opposite side glued to `fromSide b t`.** For the Klein bottle it is
$(1, t)$ or $(t, 1)$, for the torus $(t, 1)$ or $(1, t)$, for the sphere $(1, 1 - t)$ or
$(1 - t, 1)$, and for the projective plane $(1 - t, 1)$ or $(1, 1 - t)$, for `b = false` and
`b = true` respectively. -/
@[expose]
def toSide : Pattern → Bool → I → Square
  | .klein, false, t | .torus, true, t => (1, t)
  | .klein, true, t | .torus, false, t => (t, 1)
  | .sphere, false, t | .plane, true, t => (1, unitInterval.symm t)
  | .sphere, true, t | .plane, false, t => (unitInterval.symm t, 1)

private lemma skin_from (K : Pattern) (b : Bool) (t : I) :
    facePoint K (fromSide b t) = edge (K.leftPair b).1 (K.leftPair b).2 t := by
  apply ext_coord K; intro i; rw [skin_coord]; unfold coord; rw [edge_weights]
  have h := t.property
  cases K <;> cases b <;> fin_cases i <;>
      norm_num [params, roof, fromSide, leftPair, cycleOrder,
        Equiv.swap_apply_def] <;>
    grind

private lemma skin_to (K : Pattern) (b : Bool) (t : I) :
    facePoint K (K.toSide b t) = edge (K.rightPair b).1 (K.rightPair b).2 t := by
  apply ext_coord K; intro i; rw [skin_coord]; unfold coord; rw [edge_weights]
  have h := t.property
  cases K <;> cases b <;> fin_cases i <;>
      norm_num [params, roof, toSide, rightPair, cycleOrder, Equiv.swap_apply_def,
        unitInterval.symm] <;>
    grind

/-- **The edge identifications of a pattern on the tetrahedron.** For each `b` and `t`, the
point at parameter `t` on the edge `leftPair K b` is related to the point at parameter `t` on
the edge `rightPair K b`. -/
inductive BodyRel (K : Pattern) : Tetra → Tetra → Prop
  |
  seam (b : Bool) (t : I) :
    BodyRel K (edge (K.leftPair b).1 (K.leftPair b).2 t)
      (edge (K.rightPair b).1 (K.rightPair b).2 t)

/-- **The matching side identifications on the square:** `fromSide b t` is related to
`K.toSide b t`. -/
inductive SideRel (K : Pattern) : Square → Square → Prop
  | seam (b : Bool) (t : I) : SideRel K (fromSide b t) (K.toSide b t)

/-- **The tetrahedron with the two edge identifications of `K`**, as the quotient by
`BodyRel K`. -/
abbrev Body (K : Pattern) :=
  Quot (BodyRel K)

/-- **The square with the side identifications of `K`**, as the quotient by `SideRel K`. -/
abbrev Surface (K : Pattern) :=
  Quot (SideRel K)

/-- **The quotient map from the tetrahedron to `K.Body`.** -/
def bodyPt (K : Pattern) : C(Tetra, K.Body) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

/-- **The quotient map from the square to `K.Surface`.** -/
def surfacePt (K : Pattern) : C(Square, K.Surface) :=
  ⟨Quot.mk _, continuous_quot_mk⟩

lemma body_onto (K : Pattern) : Surjective K.bodyPt :=
  Quot.exists_rep

lemma surface_onto (K : Pattern) : Surjective K.surfacePt :=
  Quot.exists_rep

lemma glue (K : Pattern) (b : Bool) (t : I) :
    K.surfacePt (fromSide b t) = K.surfacePt (K.toSide b t) :=
  Quot.sound (SideRel.seam b t)

lemma body_glue (K : Pattern) (b : Bool) (t : I) :
    K.bodyPt (edge (K.leftPair b).1 (K.leftPair b).2 t) =
      K.bodyPt (edge (K.rightPair b).1 (K.rightPair b).2 t) :=
  Quot.sound (BodyRel.seam b t)

def readSquare {Z : Type} [TopologicalSpace Z] (K : Pattern) (f : C(Square, Z))
    (h : ∀ b t, f (fromSide b t) = f (K.toSide b t)) : C(K.Surface, Z) :=
  ⟨Quot.lift f
      (fun _ _ e ↦ by
        cases e with
        | seam b t => exact h b t),
    continuous_quot_lift _ f.continuous⟩

lemma read_square {Z : Type} [TopologicalSpace Z] (K : Pattern) (f : C(Square, Z))
    (h) (q : Square) : K.readSquare f h (K.surfacePt q) = f q := by
  unfold readSquare surfacePt; rfl

private def readBody {Z : Type} [TopologicalSpace Z] (K : Pattern) (f : C(Tetra, Z))
    (h :
      ∀ b t,
        f (edge (K.leftPair b).1 (K.leftPair b).2 t) =
          f (edge (K.rightPair b).1 (K.rightPair b).2 t)) :
    C(K.Body, Z) :=
  ⟨Quot.lift f
      (fun _ _ e ↦ by
        cases e with
        | seam b t => exact h b t),
    continuous_quot_lift _ f.continuous⟩

/-- **The map from `K.Body` to `K.Surface` induced by `flatten`.** -/
def retract (K : Pattern) : C(K.Body, K.Surface) :=
  readBody K (K.surfacePt.comp K.flatten)
    (by
      intro b t; change K.surfacePt (K.flatten _) = K.surfacePt (K.flatten _)
      rw [← skin_from, ← skin_to, flat_skin, flat_skin]; exact K.glue b t)

/-- **The map from `K.Surface` to `K.Body` induced by `facePoint`.** -/
def includeSurface (K : Pattern) : C(K.Surface, K.Body) :=
  K.readSquare (K.bodyPt.comp (facePoint K))
    (by
      intro b t; change K.bodyPt (facePoint K _) = K.bodyPt (facePoint K _)
      rw [skin_from, skin_to]; exact K.body_glue b t)

lemma retract_point (K : Pattern) (x : Tetra) :
    K.retract (K.bodyPt x) = K.surfacePt (K.flatten x) := by
  unfold retract readBody bodyPt; rfl

lemma include_point (K : Pattern) (q : Square) :
    K.includeSurface (K.surfacePt q) = K.bodyPt (facePoint K q) := by
  unfold includeSurface readSquare surfacePt; rfl

lemma retract_include (K : Pattern) : LeftInverse K.retract K.includeSurface := by
  intro p; obtain ⟨q, rfl⟩ := K.surface_onto p
  rw [include_point, retract_point, flat_skin]

lemma surface_embedding (K : Pattern) : IsEmbedding K.includeSurface :=
  (K.retract_include).isEmbedding K.retract.continuous K.includeSurface.continuous

-- Work in the space of paths so that the homotopy pastes through the quotient.
private def paths (K : Pattern) : C(K.Body, C(I, K.Body)) := by
  let a : C(Tetra, C(I, K.Body)) :=
    ((K.bodyPt.comp (slide K)).comp ContinuousMap.prodSwap).curry
  refine readBody K a ?_; intro b t; apply ContinuousMap.ext; intro u
  change
    K.bodyPt (slide K (u, edge (K.leftPair b).1 (K.leftPair b).2 t)) =
      K.bodyPt (slide K (u, edge (K.rightPair b).1 (K.rightPair b).2 t))
  rw [← skin_from, ← skin_to, slide_skin, slide_skin, skin_from, skin_to]
  exact K.body_glue b t

private lemma path_read (K : Pattern) (t : I) (x : Tetra) :
    paths K (K.bodyPt x) t = K.bodyPt (slide K (t, x)) := rfl

def deformation (K : Pattern) :
    (ContinuousMap.id K.Body).HomotopyRel (K.includeSurface.comp K.retract)
      (range K.includeSurface) where
  toContinuousMap := (paths K).uncurry.comp ContinuousMap.prodSwap
  map_zero_left := by
    intro y; obtain ⟨x, rfl⟩ := K.body_onto y
    change paths K (K.bodyPt x) 0 = K.bodyPt x; rw [path_read, slide0]
  map_one_left := by
    intro y; obtain ⟨x, rfl⟩ := K.body_onto y
    change paths K (K.bodyPt x) 1 = K.includeSurface (K.retract (K.bodyPt x))
    rw [path_read, slide1, retract_point, include_point]
  prop' := by
    rintro t _ ⟨q, rfl⟩; obtain ⟨x, rfl⟩ := K.surface_onto q
    change
      paths K (K.includeSurface (K.surfacePt x)) t =
        K.includeSurface (K.surfacePt x)
    rw [include_point, path_read, slide_skin]

lemma deformation_point (K : Pattern) (t : I) (x : Tetra) :
    K.deformation (t, K.bodyPt x) = K.bodyPt (K.slide (t, x)) :=
  path_read K t x

-- The cap of the tetrahedron has no thickness precisely when the A or C weight is zero.
lemma retained_faces (K : Pattern) (x : Tetra) :
    x ∈ range (facePoint K) ↔
      (x.weights (K.cycleOrder 0) = 0 ∨ x.weights (K.cycleOrder 2) = 0) := by
  constructor
  · rintro ⟨q, rfl⟩; change coord K _ 0 = 0 ∨ coord K _ 2 = 0
    rw [skin_coord, skin_coord]
    change 1 - q.1.val - q.2.val + roof q = 0 ∨ roof q = 0; unfold roof
    rcases le_total 0 (q.1.val + q.2.val - 1) with u | u
    · left; rw [max_eq_right u]; ring
    · right; rw [max_eq_left u]
  · intro h; change coord K x 0 = 0 ∨ coord K x 2 = 0 at h
    refine ⟨K.flatten x, ext_coord K (fun i ↦ ?_)⟩; rw [skin_coord]
    have h1 := sum_coord K x; have h2 := pos K x 2; have h0 := pos K x 0
    have ra : roof (K.flatten x) = coord K x 2 := by
      change
        max 0 ((coord K x 1 + coord K x 2) + (coord K x 2 + coord K x 3) - 1) = _
      rcases h with a | c
      · rw [max_eq_right (by linarith)]; linarith
      · rw [max_eq_left (by linarith)]; linarith
    have ex : (K.flatten x).1.val = coord K x 1 + coord K x 2 := rfl
    have ey : (K.flatten x).2.val = coord K x 2 + coord K x 3 := rfl
    fin_cases i <;> simp [params, ra, ex, ey]; linarith

lemma on_faces (K : Pattern) (x : Tetra) (hx : x ∈ range (facePoint K)) (t : I) :
    K.deformation (t, K.bodyPt x) = K.bodyPt x := by
  obtain ⟨q, rfl⟩ := hx
  exact K.deformation.eq_fst t ⟨K.surfacePt q, K.include_point q⟩

variable {Z : Type} [TopologicalSpace Z] [T2Space Z]

def identify (K : Pattern) (f : C(Square, Z))
    (seams : ∀ b t, f (fromSide b t) = f (K.toSide b t)) (onto : Surjective f)
    (sep : ∀ q r, f q = f r → K.surfacePt q = K.surfacePt r) : K.Surface ≃ₜ Z := by
  let g := K.readSquare f seams
  have sur : Surjective g := by
    intro z; obtain ⟨q, rfl⟩ := onto z
    exact ⟨K.surfacePt q, K.read_square f seams q⟩
  have inj : Injective g := by
    intro a b; obtain ⟨q, rfl⟩ := K.surface_onto a
    obtain ⟨r, rfl⟩ := K.surface_onto b
    rw [show g (K.surfacePt q) = f q from K.read_square ..,
      show g (K.surfacePt r) = f r from K.read_square ..]
    exact sep q r
  exact
    (Equiv.ofBijective g ⟨inj, sur⟩).toHomeomorphOfContinuousClosed g.continuous
      g.continuous.isClosedMap

lemma identify_point (K : Pattern) (f : C(Square, Z)) (seams onto sep) (q : Square) :
    K.identify f seams onto sep (K.surfacePt q) = f q := by
  unfold identify
  exact K.read_square f seams q

end Pattern

end TetrahedronPairs
