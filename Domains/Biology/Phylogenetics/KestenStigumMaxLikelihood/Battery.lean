/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Estimator
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.BlowupCount

/-!
# Batteries of tests

Roch–Sly (arXiv v2, §3.2) compare the generating phylogeny `T⁰` with an alternative `T#` by a
*battery*: `I` panels, each a pair of dense test subtrees `(Y, Z)` with roots `(y, z)`, matching
in the two trees, co-hanging in each, with root distances differing by at least `Δ` and close
in at least one of the trees; the edge sets `F_i` of the panels are pairwise disjoint in each
tree. The test sums the products of the ancestral-state estimates at the paired roots.

Here a vertex of a `UTree` is named by its address: a side bit followed by a path in that side;
the root is the left root `[false]`, and an edge is named by the address of its lower endpoint.
The path between two vertices is the symmetric difference of their sets of ancestral edges. A
test subtree rooted at `y` with leaf set `S` is the subtree below `y` pruned to `S` (unary
vertices kept, as in a restricted subtree).

Differences from the paper's definitions, chosen where we are free to:
* test roots are vertices (the constructions root test subtrees at vertices);
* density is local (each vertex on an `ℓ`-level has at least `2^ℓ - ℘` completed descendants
  `ℓ` levels below), which is what the proof of Claim 3.1 uses, and it is required of the test
  subtrees in `T⁰` only: the statistic uses the estimators of `T⁰`, and matching carries them to
  `T#`;
* matching subtrees are required to have the same distances among their leaves and from their
  roots to their leaves (the paper's matching plus its root correspondence);
* a pair is non-proximal when the graph distance of its roots is at least `γ_t`.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution MeasureTheory

variable {X : Type*}

/-! ### Addresses -/

-- The subtree at a path below the root of a rooted tree.
def rsub : RTree X → List Bool → Option (RTree X)
  | t, [] => some t
  | .leaf _, _ :: _ => none
  | .node _ l _ _, false :: p => rsub l p
  | .node _ _ _ r, true :: p => rsub r p

-- The length of the edge into the vertex at a nonempty path.
def redgeLen : RTree X → List Bool → ℝ
  | .node a _ _ _, [false] => a
  | .node _ _ b _, [true] => b
  | .node _ l _ _, false :: p => redgeLen l p
  | .node _ _ _ r, true :: p => redgeLen r p
  | _, _ => 0

-- The subtree below the vertex at an address of an unrooted tree.
def usub (T : UTree X) : List Bool → Option (RTree X)
  | false :: p => rsub T.left p
  | true :: p => rsub T.right p
  | [] => none

-- The length of the edge named by an address (the edge above that vertex, towards `[false]`).
def uw (T : UTree X) : List Bool → ℝ
  | [true] => T.len
  | false :: p => redgeLen T.left p
  | true :: p => redgeLen T.right p
  | [] => 0

-- The edges on the path from a vertex to the root `[false]`, named by their lower endpoints.
def ancE : List Bool → Finset (List Bool)
  | false :: p => ((p.inits.filter (· ≠ [])).map (false :: ·)).toFinset
  | true :: p => (p.inits.map (true :: ·)).toFinset
  | [] => ∅

/-- **Path edges.** The edges on the path between two vertices: the symmetric difference of
their sets of ancestral edges. -/
def pathE (a b : List Bool) : Finset (List Bool) := symmDiff (ancE a) (ancE b)

/-- **Graph distance.** The number of edges on the path between two vertices. -/
def gdist (a b : List Bool) : ℕ := (pathE a b).card

/-- **Evolutionary distance.** The total branch length of the edges on the path between two
vertices. -/
noncomputable def edist (T : UTree X) (a b : List Bool) : ℝ := ∑ e ∈ pathE a b, uw T e

variable [DecidableEq X]

-- The path to a leaf label below the root of a rooted tree.
def raddr : RTree X → X → Option (List Bool)
  | .leaf y, x => if x = y then some [] else none
  | .node _ l _ r, x =>
      match raddr l x with
      | some p => some (false :: p)
      | none => (raddr r x).map (true :: ·)

/-- **Leaf address.** The address of a leaf label in an unrooted tree. -/
def uaddr (T : UTree X) (x : X) : List Bool :=
  match raddr T.left x with
  | some p => false :: p
  | none => true :: (raddr T.right x).getD []

/-! ### Test subtrees -/

-- A rooted tree pruned to the leaves with labels in `S`, keeping unary vertices.
def prune (S : Finset X) : RTree X → Option (RTreeU X)
  | .leaf x => if x ∈ S then some (.leaf x) else none
  | .node a l b r =>
      match prune S l, prune S r with
      | some l', some r' => some (.node a l' b r')
      | some l', none => some (.unary a l')
      | none, some r' => some (.unary b r')
      | none, none => none

/-- **Test subtree.** The test subtree rooted at the vertex `y` with leaf set `S`: the subtree below
`y` pruned to `S`. -/
def testTree (T : UTree X) (y : List Bool) (S : Finset X) : Option (RTreeU X) :=
  (usub T y).bind (prune S)

/-- **Edges of a test subtree.** The edges of the test subtree rooted at `y` with leaf set `S`:
those strictly below `y` on the paths to the leaves in `S`. -/
def edgesBelow (T : UTree X) (y : List Bool) (S : Finset X) : Finset (List Bool) :=
  S.biUnion fun x => ((uaddr T x).inits.filter fun e => y <+: e ∧ e ≠ y).toFinset

/-- **Hat of a topping.** The hat of the `γ`-topping of a subtree rooted at `y`: the `γ` edges
immediately above `y` on its path to the root (fewer if the root is closer). -/
def hat (γ : ℕ) (y : List Bool) : Finset (List Bool) :=
  (ancE y).filter fun e => y.length < e.length + γ

/-! ### Batteries -/

/-- **Test panel.** Test roots `(y⁰, z⁰)` in `T⁰` and `(y#, z#)` in `T#`, with leaf sets `SY` of
the subtrees at `y⁰` and `y#` and `SZ` of those at `z⁰` and `z#`. -/
structure Panel (X : Type*) where
  y₀ : List Bool
  z₀ : List Bool
  y₁ : List Bool
  z₁ : List Bool
  SY : Finset X
  SZ : Finset X

/-- **Test pair in the first tree.** The cluster and co-hanging requirements for a test pair
`(y, z)` in `T`: the test subtrees exist, have leaf sets `SY` and `SZ` and are locally
`(ℓ, ℘)`-dense; their edge sets are disjoint and the path between the roots avoids both. -/
def PairOK (T : UTree X) (ℓ ℘ : ℕ) (y z : List Bool) (SY SZ : Finset X) : Prop :=
  (∃ RY, testTree T y SY = some RY ∧ RY.labels.toFinset = SY ∧ LocDense ℓ ℘ RY) ∧
  (∃ RZ, testTree T z SZ = some RZ ∧ RZ.labels.toFinset = SZ ∧ LocDense ℓ ℘ RZ) ∧
  Disjoint (edgesBelow T y SY) (edgesBelow T z SZ) ∧
  Disjoint (pathE y z) (edgesBelow T y SY ∪ edgesBelow T z SZ)

/-- **Co-hanging test pair.** The co-hanging requirements for a test pair `(y, z)` in `T`: the test
subtrees exist and have leaf sets `SY` and `SZ`; their edge sets are disjoint and the path between
the roots avoids both. -/
def PairCoh (T : UTree X) (y z : List Bool) (SY SZ : Finset X) : Prop :=
  (∃ RY, testTree T y SY = some RY ∧ RY.labels.toFinset = SY) ∧
  (∃ RZ, testTree T z SZ = some RZ ∧ RZ.labels.toFinset = SZ) ∧
  Disjoint (edgesBelow T y SY) (edgesBelow T z SZ) ∧
  Disjoint (pathE y z) (edgesBelow T y SY ∪ edgesBelow T z SZ)

/-- **Matching test subtrees.** Test subtrees rooted at `y` in `T` and `y'` in `T'` with leaf set
`S` match: the same evolutionary distances among their leaves and from their roots to their
leaves. -/
def Matching (T T' : UTree X) (y y' : List Bool) (S : Finset X) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, edist T (uaddr T a) (uaddr T b) = edist T' (uaddr T' a) (uaddr T' b)) ∧
  ∀ a ∈ S, edist T y (uaddr T a) = edist T' y' (uaddr T' a)

/-- **Edge set of a test pair.** The edge set `F` of a test pair: for roots closer than `γ_t`, the
linkage (both test subtrees and the path between the roots); otherwise the two `γ_t`-toppings. -/
def pairF (T : UTree X) (γt : ℕ) (y z : List Bool) (SY SZ : Finset X) : Finset (List Bool) :=
  if gdist y z < γt then edgesBelow T y SY ∪ edgesBelow T z SZ ∪ pathE y z
  else (edgesBelow T y SY ∪ hat γt y) ∪ (edgesBelow T z SZ ∪ hat γt z)

/-- **An `(ℓ, ℘, Γ, γ_t, I)`-battery** for `T⁰ = T₀` and `T# = T₁`, with root-distance gap `Δ`:
`I` panels whose test pairs satisfy `PairOK` in `T⁰` and `PairCoh` in `T#`, whose test subtrees
match in the two trees, whose root distances in the two trees differ by at least `Δ`, whose roots
are at graph distance less than `Γ` in one of the trees, and whose edge sets `pairF` are pairwise
disjoint in each tree. It differs from Roch–Sly's Definition 3.7 in four ways: test roots are
vertices; density is local and required in `T⁰` only; matching includes the distances from the
roots to the leaves; and a pair is non-proximal when its roots are at graph distance at least
`γ_t`.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (Definition 3.7)][roch2017phase]. -/
structure Battery (T₀ T₁ : UTree X) (ℓ ℘ Γ γt : ℕ) (Δ : ℝ) (I : ℕ) where
  /-- The test panels. -/
  panel : Fin I → Panel X
  pair₀ : ∀ i, PairOK T₀ ℓ ℘ (panel i).y₀ (panel i).z₀ (panel i).SY (panel i).SZ
  pair₁ : ∀ i, PairCoh T₁ (panel i).y₁ (panel i).z₁ (panel i).SY (panel i).SZ
  matchY : ∀ i, Matching T₀ T₁ (panel i).y₀ (panel i).y₁ (panel i).SY
  matchZ : ∀ i, Matching T₀ T₁ (panel i).z₀ (panel i).z₁ (panel i).SZ
  gap : ∀ i, Δ ≤ |edist T₀ (panel i).y₀ (panel i).z₀ - edist T₁ (panel i).y₁ (panel i).z₁|
  proximal : ∀ i, gdist (panel i).y₀ (panel i).z₀ < Γ ∨ gdist (panel i).y₁ (panel i).z₁ < Γ
  disjoint₀ : ∀ i j, i ≠ j → Disjoint
    (pairF T₀ γt (panel i).y₀ (panel i).z₀ (panel i).SY (panel i).SZ)
    (pairF T₀ γt (panel j).y₀ (panel j).z₀ (panel j).SY (panel j).SZ)
  disjoint₁ : ∀ i j, i ≠ j → Disjoint
    (pairF T₁ γt (panel i).y₁ (panel i).z₁ (panel i).SY (panel i).SZ)
    (pairF T₁ γt (panel j).y₁ (panel j).z₁ (panel j).SY (panel j).SZ)

/-! ### The test -/

variable [Fintype X]

-- The ancestral-state estimate on an optional test subtree (`0` if there is none).
noncomputable def sHatO (o : Option (RTreeU X)) (σ : X → Bool) : ℝ :=
  match o with
  | some t => sHat t σ
  | none => 0

variable {T₀ T₁ : UTree X} {ℓ ℘ Γ γt : ℕ} {Δ : ℝ} {I : ℕ}

-- The sign `α_i` of a panel: `+1` if its roots are closer in `T⁰` than in `T#`.
noncomputable def Battery.alpha (B : Battery T₀ T₁ ℓ ℘ Γ γt Δ I) (i : Fin I) : ℝ :=
  if edist T₀ (B.panel i).y₀ (B.panel i).z₀ < edist T₁ (B.panel i).y₁ (B.panel i).z₁ then 1
  else -1

/-- **Distinguishing statistic.** The statistic of a battery on `k` sites: the sum over panels and
sites of `α_i ŝ_{y_i} ŝ_{z_i}`, the estimates computed on the test subtrees of `T⁰` (which match
those of `T#`). -/
noncomputable def Battery.stat (B : Battery T₀ T₁ ℓ ℘ Γ γt Δ I) (k : ℕ)
    (data : Fin k → X → Bool) : ℝ :=
  ∑ i, ∑ j, B.alpha i * sHatO (testTree T₀ (B.panel i).y₀ (B.panel i).SY) (data j) *
    sHatO (testTree T₀ (B.panel i).z₀ (B.panel i).SZ) (data j)

/-- **Distinguishing event.** The event of a battery: the statistic exceeds the midpoint of its
means under `T⁰` and `T#`. -/
noncomputable def Battery.event (B : Battery T₀ T₁ ℓ ℘ Γ γt Δ I) (k : ℕ) :
    Set (Fin k → X → Bool) :=
  {data | (∫ d, B.stat k d ∂(Measure.pi fun _ : Fin k => (leafLaw T₀).toMeasure) +
      ∫ d, B.stat k d ∂(Measure.pi fun _ : Fin k => (leafLaw T₁).toMeasure)) / 2 < B.stat k data}

/-! ### The two propositions and their combination -/

/-- **The distinguishing condition on batteries** (Roch–Sly, Proposition 1, for the batteries
`Battery` of this formalization): for every `℘` there is `ℓ₀` such that for `ℓ ≥ ℓ₀` and every `Γ`
there is `γ₀` such that for `γ_t ≥ γ₀` some `C > 0` gives, for all regular phylogenies `T₀` and
`T₁`, every battery of size `I` for them and every number `k` of sites: its distinguishing event has
probability at most `e^{-C k I}` under `T₁`, and its complement at most `e^{-C k I}` under `T₀`.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (Proposition 1)][roch2017phase]. -/
def BatteriesDistinguish (f g Δ : ℝ) : Prop :=
  ∀ ℘ : ℕ, ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∀ Γ : ℕ, ∃ γ₀ : ℕ, ∀ γt ≥ γ₀, ∃ C : ℝ, 0 < C ∧
    ∀ n : ℕ, ∀ T₀ ∈ regPhylo f g Δ n, ∀ T₁ ∈ regPhylo f g Δ n, ∀ (I : ℕ)
      (B : Battery T₀ T₁ ℓ ℘ Γ γt Δ I) (k : ℕ),
        (datasetLaw T₀ k).real (B.event k)ᶜ ≤ Real.exp (-C * k * I) ∧
          (datasetLaw T₁ k).real (B.event k) ≤ Real.exp (-C * k * I)

/-- **The existence condition for large batteries** (Roch–Sly, Proposition 3, for the batteries
`Battery` of this formalization, with `℘ = 5`): there is `ℓ₁` such that for `ℓ ≥ ℓ₁` there is `Γ`
such that for every `γ_t ≥ Γ` divisible by `ℓ` some `c > 0` gives, for regular phylogenies on
`n ≥ 2` taxa with different split sets, a battery of size at least `c` times their blow-up distance.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (Proposition 3)][roch2017phase]. -/
def BatteriesExist (f g Δ : ℝ) : Prop :=
  ∃ ℓ₁ : ℕ, ∀ ℓ ≥ ℓ₁, ∃ Γ : ℕ, ∀ γt ≥ Γ, ℓ ∣ γt → ∃ c : ℝ, 0 < c ∧
    ∀ n : ℕ, 2 ≤ n → ∀ T₀ ∈ regPhylo f g Δ n, ∀ T₁ ∈ regPhylo f g Δ n,
      utreeSplitSet T₁ ≠ utreeSplitSet T₀ →
        ∃ (I : ℕ) (_ : Battery T₀ T₁ ℓ 5 Γ γt Δ I), c * blowupDist T₀ T₁ ≤ I

/-- **Batteries give the distance-dependent test.** If batteries are distinguishing and large
batteries exist (`BatteriesDistinguish f g Δ` and `BatteriesExist f g Δ`), then
`BlowupTest f g Δ C₁ C₂` holds for some `C₁ ≥ 0` and `C₂ > 0`.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (proof of Theorem 3, from Propositions 1 and 3)][roch2017phase]. -/
theorem blowupTest_of_batteries {f g Δ : ℝ} (h41 : BatteriesDistinguish f g Δ)
    (h53 : BatteriesExist f g Δ) : ∃ C₁ C₂ : ℝ, 0 ≤ C₁ ∧ 0 < C₂ ∧ BlowupTest f g Δ C₁ C₂ := by
  obtain ⟨ℓ₀, h41⟩ := h41 5
  obtain ⟨ℓ₁, h53⟩ := h53
  set ℓ := max (max ℓ₀ ℓ₁) 1
  obtain ⟨Γ, h53⟩ := h53 ℓ ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨γ₀, h41⟩ := h41 ℓ ((le_max_left _ _).trans (le_max_left _ _)) Γ
  have hℓ1 : 1 ≤ ℓ := le_max_right _ _
  set γt := ℓ * (γ₀ + Γ)
  have hγ : γ₀ + Γ ≤ γt := Nat.le_mul_of_pos_left _ hℓ1
  obtain ⟨C, hC, h41⟩ := h41 γt (by omega)
  obtain ⟨c, hc, h53⟩ := h53 γt (by omega) (Dvd.intro _ rfl)
  refine ⟨2, C * c, by norm_num, mul_pos hC hc, ?_⟩
  intro n hn T₀ hT₀ T hT hsplit k
  obtain ⟨I, B, hI⟩ := h53 n hn T₀ hT₀ T hT hsplit
  obtain ⟨h1, h2⟩ := h41 n T₀ hT₀ T hT I B k
  refine ⟨(B.event k)ᶜ, ?_⟩
  rw [compl_compl]
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have hexp : Real.exp (-C * k * I) ≤ Real.exp (-(C * c) * k * blowupDist T₀ T) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hI (mul_nonneg hC.le hk)
    nlinarith
  linarith

/-- **The phase transition from batteries.** Let `ΨML` be a maximum-likelihood estimator over
`𝕐_{f,g}[Δ]` with `0 < Δ < f ≤ g` and `0 < δ < 1`. If batteries are distinguishing and large
batteries exist (`BatteriesDistinguish f g Δ` and `BatteriesExist f g Δ`) whenever `g` is below the
Kesten–Stigum threshold, then: when `g` is below the threshold, some `κ` has `⌈κ log n⌉₊` sites
solve the reconstruction problem at every `n ≥ 2`; when `g` is at or above it, some `K` has `n^K`
sites do so. The polynomial regime follows the source's polynomial bound (§2.3), with a quartet
test derived here.

Source: [S. Roch and A. Sly, *Phase transition in the sample complexity of likelihood-based
phylogeny inference* (proof of Theorem 3, from Propositions 1 and 3, and §2.3)][roch2017phase]. -/
theorem mlSeqLength_kestenStigum_of_batteries
    (Δ f g δ : ℝ) (hΔ : 0 < Δ) (hf : Δ < f)
    (hfg : f ≤ g) (hδ : 0 < δ) (hδ1 : δ < 1)
    (ΨML : ReconMethod) (hML : IsMaxLikelihood ΨML f g Δ)
    (hbat : g < kestenStigumThreshold → BatteriesDistinguish f g Δ ∧ BatteriesExist f g Δ) :
    (g < kestenStigumThreshold →
      ∃ κ : ℝ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n ⌈κ * Real.log (n : ℝ)⌉₊) ∧
    (kestenStigumThreshold ≤ g →
      ∃ K : ℕ, ∀ n : ℕ, 2 ≤ n →
        SolvesWith ΨML f g Δ δ n (n ^ K)) :=
  mlSeqLength_kestenStigum_of_test Δ f g δ hΔ hf hfg hδ hδ1 ΨML hML fun hg =>
    blowupTest_of_batteries (hbat hg).1 (hbat hg).2

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
