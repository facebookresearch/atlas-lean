/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.UniformOn
public import Mathlib.Topology.ContinuousMap.Compact

@[expose] public section

namespace WantedExt.Biology.CubicalRandomWalkWanted

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

/-- A unit cube with its Euclidean, rather than maximum-coordinate, metric. -/
abbrev Cube (k : ℕ) := {u : EuclideanSpace ℝ (Fin k) // ∀ i, u i ∈ Set.Icc 0 1}

/-- The open cell of a unit cube. -/
def cubeInterior (k : ℕ) : Set (Cube k) := {u | ∀ i, 0 < u.1 i ∧ u.1 i < 1}

/-- A face, specified by the coordinates fixed at zero or one. -/
def cubeFace (k : ℕ) (a : Fin k → Option Bool) : Set (Cube k) :=
  {u | ∀ i b, a i = some b → u.1 i = if b then 1 else 0}

/-- An isometric parametrization of a coordinate face, including the whole cube. -/
def IsFaceEmbedding (k l : ℕ) (e : Cube k → Cube l) : Prop :=
  Isometry e ∧ ∃ a : Fin l → Option Bool,
    (Finset.univ.filter fun i => a i = none).card = k ∧ Set.range e = cubeFace l a

/-- A cubical complex of dimension at most `n` on the metric space `X`: cells `Cell k`, nonempty
only for `k ≤ n`, each with a chart `chart k c : Cube k → X` that is a topological embedding; the
charts cover `X`; charts of different cells never agree at interior points of their cubes; every
coordinate face of a cell's cube is, through a face embedding, the chart of another cell; two charts
that meet at a point both restrict, through face embeddings, to the chart of one common cell through
that point; and the distance between two points is the infimum, over finite chains of points in
which consecutive points lie in the chart of one cell, of the sum of the Euclidean distances between
their cube coordinates. -/
structure CubicalComplex (n : ℕ) (X : Type*) [MetricSpace X] where
  Cell : ℕ → Type
  chart : (k : ℕ) → Cell k → Cube k → X
  dimension : ∀ k, Nonempty (Cell k) → k ≤ n
  embedding : ∀ k c, Topology.IsEmbedding (chart k c)
  cover : ∀ x, ∃ k c u, chart k c u = x
  interiors : ∀ k l c d u v, u ∈ cubeInterior k → v ∈ cubeInterior l →
    chart k c u = chart l d v → k = l ∧ HEq c d
  faces : ∀ (k : ℕ) (c : Cell k) (a : Fin k → Option Bool),
    ∃ (l : ℕ) (d : Cell l) (e : Cube l → Cube k),
    IsFaceEmbedding l k e ∧ Set.range e = cubeFace k a ∧ chart l d = chart k c ∘ e
  gluing : ∀ k l c d u v, chart k c u = chart l d v →
    ∃ (j : ℕ) (a : Cell j) (e : Cube j → Cube k) (f : Cube j → Cube l) (w : Cube j),
      IsFaceEmbedding j k e ∧ IsFaceEmbedding j l f ∧
      chart j a = chart k c ∘ e ∧ chart j a = chart l d ∘ f ∧ e w = u ∧ f w = v
  lengthMetric : ∀ x y, dist x y = sInf {L | ∃ (r : ℕ) (p : Fin (r + 1) → X)
    (k : Fin r → ℕ) (c : ∀ i, Cell (k i)) (a b : ∀ i, Cube (k i)),
    p 0 = x ∧ p (Fin.last r) = y ∧
    (∀ i, chart (k i) (c i) (a i) = p i.castSucc ∧
      chart (k i) (c i) (b i) = p i.succ) ∧ L = ∑ i, dist (a i) (b i)}

/-- The open cell of the cell `c`: the image under its chart of the interior of the unit cube
`Cube k`. -/
def openCell {n : ℕ} {X : Type*} [MetricSpace X] (C : CubicalComplex n X)
    (k : ℕ) (c : C.Cell k) : Set X := C.chart k c '' cubeInterior k

/-- The closed codimension-one cell is a face of the top-dimensional cell. -/
def Incident {n : ℕ} {X : Type*} [MetricSpace X] (C : CubicalComplex n X)
    (c : C.Cell n) (f : C.Cell (n - 1)) : Prop :=
  Set.range (C.chart (n - 1) f) ⊆ Set.range (C.chart n c)

/-- The bipartite top-cell/face incidence graph. -/
def incidenceGraph {n : ℕ} {X : Type*} [MetricSpace X] (C : CubicalComplex n X) :
    SimpleGraph (C.Cell n ⊕ C.Cell (n - 1)) where
  Adj a b := match a, b with
    | Sum.inl c, Sum.inr f => Incident C c f
    | Sum.inr f, Sum.inl c => Incident C c f
    | _, _ => False
  symm := ⟨by rintro (a | a) (b | b) <;> simp_all⟩
  loopless := ⟨by rintro (a | a) <;> simp⟩

/-- A codimension-one face in cube coordinates. -/
def sideFace (n : ℕ) (s : Fin n × Bool) : Set (Cube n) :=
  {u | u.1 s.1 = if s.2 then 1 else 0}

/-- Face data for a cubical complex `C`: for each top cell `c` and side `s`, a codimension-one cell
`face c s` whose closed cell is the image under the chart of `c` of the side face `s`; for each
codimension-one cell `f`, a positive number `degree f` and an enumeration `neighbor f` that lists
every top cell incident to `f` exactly once; and for each `c`, `s` and index `j`, an isometry
`identify c s j` of the unit cube that maps coordinates in the selected cube `neighbor (face c s) j`
back to those of `c`, compatibly with the two charts on the shared side face; when the selected cube
is `c` itself, `identify c s j` is the identity. -/
structure FaceAtlas {n : ℕ} {X : Type*} [MetricSpace X] (C : CubicalComplex n X) where
  face : C.Cell n → Fin n × Bool → C.Cell (n - 1)
  faceImage : ∀ c s, Set.range (C.chart (n - 1) (face c s)) = C.chart n c '' sideFace n s
  degree : C.Cell (n - 1) → ℕ
  degree_pos : ∀ f, 0 < degree f
  neighbor : (f : C.Cell (n - 1)) → Fin (degree f) → C.Cell n
  neighbor_injective : ∀ f, Function.Injective (neighbor f)
  neighbor_complete : ∀ f c, Incident C c f ↔ ∃ j, neighbor f j = c
  identify : (c : C.Cell n) → (s : Fin n × Bool) →
    Fin (degree (face c s)) → Cube n ≃ᵢ Cube n
  identify_face : ∀ c s j u, u ∈ sideFace n s →
    C.chart n (neighbor (face c s) j) ((identify c s j).symm u) = C.chart n c u
  identify_self : ∀ c s j, neighbor (face c s) j = c → identify c s j = IsometryEquiv.refl _

/-- The chronological face record suppresses consecutive returns to the same face. -/
def FaceRecord {Y F : Type*} (t₀ : ℝ) (onFace : F → Y → Prop)
    (η : Set.Icc (0 : ℝ) t₀ → Y) (r : ℕ) (f : Fin r → F) : Prop :=
  ∃ τ : Fin r → Set.Icc (0 : ℝ) t₀, StrictMono τ ∧
    (∀ i, onFace (f i) (η (τ i))) ∧
    (∀ i j : Fin r, (i : ℕ) + 1 = (j : ℕ) → f i ≠ f j) ∧
    ∀ t a, onFace a (η t) → ∃ i, τ i ≤ t ∧ a = f i ∧ ∀ j, τ j ≤ t → j ≤ i

/-- A reduced crossing walk from the top cell `c₀`: top cells `cells 0 = c₀, …, cells steps`, each
next cell being the top cell `choices i` that the atlas selects among those incident to the side
face `sides i` of the current cell, with no codimension-one face crossed twice in a row; together
with the cube isometries `frames` (the identity for `c₀`, then composed with the atlas
identification at each crossing) that unfold each cube into the coordinates of the initial cube, and
the sides `projected i` of the initial cube onto which the crossed side faces unfold. -/
structure CrossingWalk {n : ℕ} {X : Type*} [MetricSpace X] (C : CubicalComplex n X)
    (A : FaceAtlas C) (c₀ : C.Cell n) where
  steps : ℕ
  cells : Fin (steps + 1) → C.Cell n
  sides : Fin steps → Fin n × Bool
  choices : (i : Fin steps) → Fin (A.degree (A.face (cells i.castSucc) (sides i)))
  frames : Fin (steps + 1) → Cube n ≃ᵢ Cube n
  projected : Fin steps → Fin n × Bool
  start : cells 0 = c₀
  frame_start : frames 0 = IsometryEquiv.refl _
  next : ∀ i : Fin steps, cells i.succ =
    A.neighbor (A.face (cells i.castSucc) (sides i)) (choices i)
  unfold_next : ∀ i : Fin steps, frames i.succ =
    (A.identify (cells i.castSucc) (sides i) (choices i)).trans (frames i.castSucc)
  projected_face : ∀ i : Fin steps,
    frames i.castSucc '' sideFace n (sides i) = sideFace n (projected i)
  nonrepeat : ∀ i j : Fin steps, (i : ℕ) + 1 = (j : ℕ) →
    A.face (cells i.castSucc) (sides i) ≠ A.face (cells j.castSucc) (sides j)

/-- Continuous paths with the prescribed initial point. -/
def Path (X : Type*) [TopologicalSpace X] (t₀ : ℝ) (ht : 0 < t₀) (x₀ : X) :=
  {η : C(Set.Icc (0 : ℝ) t₀, X) // η ⟨0, le_rfl, ht.le⟩ = x₀}

/-- The reflected cube path law uses the ordinary Borel measurable space. -/
instance cubePathMeasurableSpace (n : ℕ) (t₀ : ℝ) :
    MeasurableSpace C(Set.Icc (0 : ℝ) t₀, Cube n) := borel _

/-- Endpoint evaluation, without imposing a Borel measurable space on the path space. -/
def endpoint {X : Type*} [TopologicalSpace X] {t₀ : ℝ} {ht : 0 < t₀} {x₀ : X}
    (η : Path X t₀ ht x₀) : X := η.1 ⟨t₀, ht.le, le_rfl⟩

/-- A crossing cylinder: a reduced face record, the cubes of its successful face-to-face
excursions, and a Borel endpoint condition. Excursions returning to the same face are ignored. -/
def crossingCylinder {n : ℕ} {X : Type*} [MetricSpace X] (C : CubicalComplex n X)
    (A : FaceAtlas C) (c₀ : C.Cell n) (t₀ : ℝ) (ht : 0 < t₀) (x₀ : X)
    (w : CrossingWalk C A c₀) (U : Set X) : Set (Path X t₀ ht x₀) :=
  {η | endpoint η ∈ U ∧ endpoint η ∈ openCell C n (w.cells (Fin.last w.steps)) ∧
    ∃ τ : Fin w.steps → Set.Icc (0 : ℝ) t₀,
      StrictMono τ ∧
      (∀ i, η.1 (τ i) ∈ openCell C (n - 1)
        (A.face (w.cells i.castSucc) (w.sides i))) ∧
      (∀ t f, η.1 t ∈ openCell C (n - 1) f → ∃ i, τ i ≤ t ∧
        f = A.face (w.cells i.castSucc) (w.sides i) ∧ ∀ j, τ j ≤ t → j ≤ i) ∧
      (∀ t, (∀ i, t < τ i) → η.1 t ∈ openCell C n c₀) ∧
      ∀ i, ∃ s : Set.Icc (0 : ℝ) t₀, τ i ≤ s ∧
        η.1 s ∈ openCell C (n - 1) (A.face (w.cells i.castSucc) (w.sides i)) ∧
        (s : ℝ) < (if h : i.1 + 1 < w.steps then (τ ⟨i.1 + 1, h⟩ : ℝ) else t₀) ∧
        ∀ t, s < t →
          (t : ℝ) < (if h : i.1 + 1 < w.steps then (τ ⟨i.1 + 1, h⟩ : ℝ) else t₀) →
          η.1 t ∈ openCell C n (w.cells i.succ)}

/-- The regular path domain: paths that avoid every cell of codimension at least two and lie in the
crossing cylinder, with no endpoint condition, of some reduced crossing walk from `c₀`, so that
their endpoint is in an open top cell and their reduced crossing record is finite. -/
def RegularPath {n : ℕ} {X : Type*} [MetricSpace X]
    (C : CubicalComplex n X) (A : FaceAtlas C) (c₀ : C.Cell n)
    (t₀ : ℝ) (ht : 0 < t₀) (x₀ : X) :=
  {η : Path X t₀ ht x₀ //
    (∀ t k c u, k + 2 ≤ n → C.chart k c u ≠ η.1 t) ∧
    ∃ w : CrossingWalk C A c₀, η ∈ crossingCylinder C A c₀ t₀ ht x₀ w Set.univ}

/-- Endpoint evaluation on the regular path domain `RegularPath`. -/
def regularEndpoint {n : ℕ} {X : Type*} [MetricSpace X]
    {C : CubicalComplex n X} {A : FaceAtlas C} {c₀ : C.Cell n}
    {t₀ : ℝ} {ht : 0 < t₀} {x₀ : X}
    (η : RegularPath C A c₀ t₀ ht x₀) : X := endpoint η.1

/-- Definition 5's measurable space, generated only by crossing cylinders with Borel endpoints. -/
@[instance_reducible] def crossingMeasurableSpace {n : ℕ} {X : Type*} [MetricSpace X]
    (C : CubicalComplex n X) (A : FaceAtlas C) (c₀ : C.Cell n)
    (t₀ : ℝ) (ht : 0 < t₀) (x₀ : X) : MeasurableSpace (RegularPath C A c₀ t₀ ht x₀) :=
  MeasurableSpace.generateFrom {S | ∃ (w : CrossingWalk C A c₀) (U : Set X),
    @MeasurableSet X (borel X) U ∧ S = Subtype.val ⁻¹' crossingCylinder C A c₀ t₀ ht x₀ w U}

/-- The triangle-wave folding of the real line into the unit interval. -/
noncomputable def foldCoordinate (x : ℝ) : ℝ :=
  let z := x - 2 * ⌊x / 2⌋
  if z ≤ 1 then z else 2 - z

/-- The weight of a reduced crossing walk: the product, over its crossings, of `1 / d`, where `d` is
the number of top cells incident to the crossed codimension-one face, the current cell included. -/
noncomputable def crossingWeight {n : ℕ} {X : Type*} [MetricSpace X]
    {C : CubicalComplex n X} {A : FaceAtlas C} {c₀ : C.Cell n}
    (w : CrossingWalk C A c₀) : ℝ≥0∞ :=
  ∏ i, ((A.degree (A.face (w.cells i.castSucc) (w.sides i)) : ℝ≥0∞))⁻¹

/-- The paths `ρ : [0, t₀] → Cube n` in the unit cube whose face record on the cube's side faces is
the walk's projected side sequence `w.projected`, whose endpoint `ρ t₀` lies in the open cube, and
whose endpoint, carried back by the walk's last frame and its last cell's chart, lies in `U`. -/
def projectedCylinder {n : ℕ} {X : Type*} [MetricSpace X]
    (C : CubicalComplex n X) (A : FaceAtlas C) (c₀ : C.Cell n)
    (t₀ : ℝ) (ht : 0 < t₀) (w : CrossingWalk C A c₀) (U : Set X) :
    Set C(Set.Icc (0 : ℝ) t₀, Cube n) :=
  {ρ | FaceRecord t₀ (fun s u => u ∈ sideFace n s) ρ w.steps w.projected ∧
    ρ ⟨t₀, ht.le, le_rfl⟩ ∈ cubeInterior n ∧
    C.chart n (w.cells (Fin.last w.steps))
      ((w.frames (Fin.last w.steps)).symm (ρ ⟨t₀, ht.le, le_rfl⟩)) ∈ U}

/-- One-step reflection; admissible increments cross at most one face. -/
noncomputable def reflectOnce (z : ℝ) : ℝ := if z < 0 then -z else if 1 < z then 2 - z else z

/-- An interior cube label and closed-cube coordinates are retained even at a face. -/
def WalkState {n : ℕ} {X : Type*} [MetricSpace X] (C : CubicalComplex n X) := C.Cell n × Cube n

/-- One move of Algorithm 1 of T. M. W. Nye, "Convergence of random walks to Brownian motion on
cubical complexes" (arXiv:1508.02906): the input `(k, δ, ξ)` moves coordinate `k` of the current
cube by `δ`. If the new coordinate stays in `[0,1]`, the cell is kept; if it leaves `[0,1]` through
the side face `(k, 0)` or `(k, 1)` by at most one unit, the coordinate is reflected back once and
the walk continues, through the atlas identification, in the incident top cell with index
`⌊ξ d⌋ mod d` among the `d` top cells incident to that face, the current cell included; for `ξ`
uniform on `[0,1)` this choice is uniform. An increment that would cross more than one face leaves
the state unchanged, so the update is total. -/
noncomputable def walkStep {n : ℕ} {X : Type*} [MetricSpace X]
    (C : CubicalComplex n X) (A : FaceAtlas C)
    (y : WalkState C) (input : Fin n × ℝ × ℝ) : WalkState C := by
  classical
  let k := input.1
  let z := y.2.1 k + input.2.1
  let v := WithLp.toLp 2 (Function.update (fun i => y.2.1 i) k (reflectOnce z))
  exact if h : ∀ i, v i ∈ Set.Icc 0 1 then
    if z < 0 ∨ 1 < z then
      let s : Fin n × Bool := (k, decide (1 < z))
      let j : Fin (A.degree (A.face y.1 s)) :=
        ⟨Nat.floor (input.2.2 * A.degree (A.face y.1 s)) % A.degree (A.face y.1 s),
          Nat.mod_lt _ (A.degree_pos _)⟩
      (A.neighbor (A.face y.1 s) j, (A.identify y.1 s j).symm ⟨v, h⟩)
    else (y.1, ⟨v, h⟩)
  else y

/-- Exactly `r` moves from the given initial state. -/
noncomputable def runWalk {n : ℕ} {X : Type*} [MetricSpace X]
    (C : CubicalComplex n X) (A : FaceAtlas C) (y₀ : WalkState C)
    (input : ℕ → Fin n × ℝ × ℝ) : ℕ → WalkState C
  | 0 => y₀
  | r + 1 => walkStep C A (runWalk C A y₀ input r) (input r)

/-- The law of one move: a coordinate uniform on `Fin n`, a displacement uniform on the open
interval `(-√(3 t₀ / m), √(3 t₀ / m))`, and a face-choice number uniform on `[0, 1)`, independent of
each other. -/
noncomputable def moveMeasure (n : ℕ) (t₀ : ℝ) (m : ℕ) : Measure (Fin n × ℝ × ℝ) :=
  (uniformOn (Set.univ : Set (Fin n))).prod
    ((cond volume (Set.Ioo (-Real.sqrt (3 * t₀ / m)) (Real.sqrt (3 * t₀ / m)))).prod
      (cond volume (Set.Ico (0 : ℝ) 1)))

/-- Endpoint convergence of Algorithm 1 to Brownian motion on a locally finite cubical complex.
The dimension is positive so that uniform coordinate selection is defined. The finite face
atlas enumerates every incident cube, including the current cube. The Brownian specification
uses Definition 5's crossing sigma algebra and its cylinder formula: independent standard real
Brownian coordinates are folded at zero and one, then lifted with independent uniform face
choices. The path domain discards paths that meet codimension-two faces or end on a
codimension-one face. Endpoint measurability is required only for
that restricted sigma algebra. For the walk, only eventually admissible indices `m > 0` with
`sqrt (3 t₀ / m) < 1` are constrained; their increments have variance `t₀ / m`, and the endpoint
is taken after exactly `mn` moves. Linear interpolation has the same endpoint.

The conclusion concerns endpoint probability measures, together with the null-boundary Borel
set formulation, and imposes no curvature assumption.

Sources: T. M. W. Nye, "Convergence of random walks to Brownian motion on cubical complexes"
(2015), Definition 5, Algorithm 1, Theorem 10 and Section 5,
https://doi.org/10.48550/arXiv.1508.02906; published as "Random walks and Brownian motion on
cubical complexes", Stochastic Processes and their Applications 130 (2020), 2185–2199,
https://doi.org/10.1016/j.spa.2019.06.013. -/
theorem_wanted tendsto_randomWalk_brownian_endpoint
    (n : ℕ) (hn : 0 < n) (X : Type*) [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (C : CubicalComplex n X) (htop : Nonempty (C.Cell n))
    (hloc : LocallyFinite (fun c : Σ k, C.Cell k => Set.range (C.chart c.1 c.2)))
    (hconn : (incidenceGraph C).Connected) (A : FaceAtlas C)
    (t₀ : ℝ) (ht : 0 < t₀) (c₀ : C.Cell n) (u₀ : Cube n)
    (hu : u₀ ∈ cubeInterior n)
    (Ω : Type*) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (b : Fin n → ℝ≥0 → Ω → ℝ)
    (hb : ∀ i, IsBrownianReal (b i) P)
    (hind : iIndepFun (fun i ω t => b i t ω) P)
    (ρ : Ω → C(Set.Icc (0 : ℝ) t₀, Cube n))
    (hρ : ∀ᵐ ω ∂P, ∀ t i, (ρ ω t).1 i =
      foldCoordinate (u₀.1 i + b i ⟨t.1, t.2.1⟩ ω))
    (R : ProbabilityMeasure C(Set.Icc (0 : ℝ) t₀, Cube n))
    (hR : HasLaw ρ (R : Measure _) P)
    (B : @Measure (RegularPath C A c₀ t₀ ht (C.chart n c₀ u₀))
      (crossingMeasurableSpace C A c₀ t₀ ht (C.chart n c₀ u₀)))
    (hB : @IsProbabilityMeasure _
      (crossingMeasurableSpace C A c₀ t₀ ht (C.chart n c₀ u₀)) B)
    (hB_cyl : ∀ (w : CrossingWalk C A c₀) (U : Set X), MeasurableSet U →
      B (Subtype.val ⁻¹' crossingCylinder C A c₀ t₀ ht (C.chart n c₀ u₀) w U) =
        crossingWeight w * (R : Measure _) (projectedCylinder C A c₀ t₀ ht w U))
    (hB_eval : @Measurable _ _
      (crossingMeasurableSpace C A c₀ t₀ ht (C.chart n c₀ u₀)) _ regularEndpoint)
    (μ : ProbabilityMeasure X)
    (hμ : ∀ U : Set X, MeasurableSet U →
      (μ : Measure X) U = B (regularEndpoint ⁻¹' U))
    (ΩW : Type*) [MeasurableSpace ΩW]
    (PW : ℕ → Measure ΩW) (input : ℕ → ℕ → ΩW → Fin n × ℝ × ℝ)
    (W : ℕ → ProbabilityMeasure X)
    (hW : ∀ᶠ m : ℕ in atTop, 0 < m ∧ Real.sqrt (3 * t₀ / m) < 1 ∧
      IsProbabilityMeasure (PW m) ∧ iIndepFun (input m) (PW m) ∧
      (∀ j, HasLaw (input m j) (moveMeasure n t₀ m) (PW m)) ∧
      HasLaw (fun ω => C.chart n
        (runWalk C A (c₀, u₀) (fun j => input m j ω) (m * n)).1
        (runWalk C A (c₀, u₀) (fun j => input m j ω) (m * n)).2)
        (W m : Measure X) (PW m)) :
    Tendsto W atTop (𝓝 μ) ∧
      ∀ U : Set X, MeasurableSet U → (μ : Measure X) (frontier U) = 0 →
        Tendsto (fun m => (W m : Measure X) U) atTop (𝓝 ((μ : Measure X) U))

end WantedExt.Biology.CubicalRandomWalkWanted
