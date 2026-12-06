/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Streaming.Algorithm
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

universe u

@[expose] public section

namespace MathlibExt.Probability.Streaming.Graph

/-- An unordered pair of distinct vertices. -/
abbrev Edge (V : Type*) := {e : Sym2 V // ¬ e.IsDiag}

/-- `true` inserts an edge and `false` deletes it. -/
abbrev Update (V : Type*) := Edge V × Bool

/-- Every edge of the graph occurs once; there is no restriction on its order. -/
def IsInsertionOnly {V : Type*} (G : SimpleGraph V) (l : List (Edge V)) : Prop :=
  l.Nodup ∧ ∀ e : Edge V, e ∈ l ↔ e.val ∈ G.edgeSet

open Classical in
/-- Accumulated signed multiplicity of an unordered pair. -/
noncomputable def multiplicity {V : Type*} (l : List (Update V)) (e : Sym2 V) : ℤ :=
  (l.map fun u => if u.1.val = e then if u.2 then (1 : ℤ) else -1 else 0).sum

/-- A dynamic stream is a strict turnstile stream of a simple graph. -/
def IsDynamic {V : Type*} (l : List (Update V)) : Prop :=
  ∀ k : ℕ, k ≤ l.length → ∀ e : Sym2 V,
    multiplicity (l.take k) e = 0 ∨ multiplicity (l.take k) e = 1

/-- The graph consisting of pairs with final multiplicity one. -/
noncomputable def finalGraph {V : Type*} (l : List (Update V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | multiplicity l e = 1}

/-- A fixed-pass machine. Each transition receives fresh coins; any coins retained for
later use must be encoded in the `s`-bit state. `none` marks the beginning of a pass. -/
structure PassAlgorithm (α : Type*) (p s b : ℕ) where
  init : Fin (2 ^ b) → Fin (2 ^ s)
  step : Fin p → Fin (2 ^ s) → Option α → Fin (2 ^ b) → Fin (2 ^ s)
  out : Fin (2 ^ s) → ℝ

/-- The same stream in the same order on each of the `p` passes, with pass boundaries. -/
def passInputs {α : Type*} (p : ℕ) (l : List α) : List (Fin p × Option α) :=
  (List.finRange p).flatMap fun i => (none :: l.map some).map fun a => (i, a)

/-- A finite independent coin tape implementing the machine using `StreamingAlgorithm`.
Only the fresh block at the current position is passed to `step`; the output sees no tape.
On the indexed `passInputs`, positions are distinct and the modular index never wraps. -/
def streamingImplementation {α : Type*} {p s b : ℕ} (A : PassAlgorithm α p s b) (N : ℕ) :
    StreamingAlgorithm ((Fin p × Option α) × ℕ) (Fin (N + 1) → Fin (2 ^ b)) s where
  init := fun r => A.init (r 0)
  step := fun r q a => A.step a.1.1 q a.1.2
    (r ⟨(a.2 + 1) % (N + 1), Nat.mod_lt _ (Nat.succ_pos N)⟩)
  out := fun _ q => A.out q

/-- Failure probability over independent, uniformly distributed fresh coin blocks. -/
noncomputable def failureProbability {α : Type*} {p s b : ℕ}
    (A : PassAlgorithm α p s b) (l : List α) (ok : ℝ → Prop) : ℝ :=
  let inputs := passInputs p l
  (streamingImplementation A inputs.length).failProb (fun _ y => ok y)
    (inputs.mapIdx fun j a => (a, j))

open Classical in
/-- An enumeration of the graph's edges, used only to enumerate all permutations. -/
noncomputable def edgeEnumeration {V : Type*} [Fintype V] (G : SimpleGraph V) : List (Edge V) :=
  G.edgeFinset.attach.toList.map fun e =>
    ⟨e.val, G.not_isDiag_of_mem_edgeFinset e.property⟩

/-- Uniformly average coin failure over all edge orders. The separate averages implement
independence of the edge permutation and the machine's coins. -/
noncomputable def randomOrderFailure {V : Type*} [Fintype V] {p s b : ℕ}
    (A : PassAlgorithm (Update V) p s b) (G : SimpleGraph V) (ok : ℝ → Prop) : ℝ :=
  ((edgeEnumeration G).permutations.map fun l =>
    failureProbability A (l.map fun e => (e, true)) ok).sum /
      ((edgeEnumeration G).length.factorial : ℝ)

/-- A family whose charged state size is indexed by the actual number of vertices. -/
structure AlgorithmFamily (p : ℕ) where
  stateBits : ℕ → ℝ → ℕ
  coinBits : ℕ → ℝ → ℕ
  algorithm : ∀ (V : Type u) [Fintype V] (ε : ℝ),
    PassAlgorithm (Update V) p (stateBits (Fintype.card V) ε) (coinBits (Fintype.card V) ε)

/-- Near-linear space, uniformly in the accuracy parameter. `factor = fun _ => 1` means
no accuracy dependence; `factor = fun ε => (1 / ε) ^ d` states polynomial dependence.
The multiplicative constant, exponent and threshold are absolute. -/
def HasSemiStreamingSpace {p : ℕ} (A : AlgorithmFamily.{u} p) (factor : ℝ → ℝ) : Prop :=
  0 < p ∧ (∀ ε : ℝ, 0 < ε → ε < 1 → 0 < factor ε) ∧
    ∃ C : ℝ, 0 < C ∧ ∃ c n₀ : ℕ, 2 ≤ n₀ ∧
      ∀ (V : Type u) [Fintype V], n₀ ≤ Fintype.card V →
        ∀ ε : ℝ, 0 < ε → ε < 1 →
          (A.stateBits (Fintype.card V) ε : ℝ) ≤
            C * Fintype.card V * (Real.log (Fintype.card V)) ^ c * factor ε

/-- The three graph-stream models. -/
inductive StreamModel
  | insertionOnly
  | dynamic
  | randomOrder

/-- Correctness of a numerical output for a graph and an accuracy parameter. -/
abbrev Correctness := (V : Type u) → [Fintype V] → ℝ → SimpleGraph V → ℝ → Prop

/-- A failure bound on every input graph; adversarial orders and dynamic streams are
universally quantified, whereas random order is averaged independently of the coins. -/
noncomputable def FailureBound {p : ℕ} (mode : StreamModel) (A : AlgorithmFamily.{u} p)
    (ok : Correctness.{u}) (V : Type u) [Fintype V] (ε δ : ℝ) : Prop :=
  match mode with
  | .insertionOnly => ∀ (G : SimpleGraph V) (l : List (Edge V)),
      IsInsertionOnly G l →
        failureProbability (A.algorithm V ε) (l.map fun e => (e, true)) (ok V ε G) ≤ δ
  | .dynamic => ∀ l : List (Update V), IsDynamic l →
      failureProbability (A.algorithm V ε) l (ok V ε (finalGraph l)) ≤ δ
  | .randomOrder => ∀ G : SimpleGraph V,
      randomOrderFailure (A.algorithm V ε) G (ok V ε G) ≤ δ

/-- High probability with one positive exponent and threshold for the entire family. -/
noncomputable def SucceedsWithHighProbability {p : ℕ} (mode : StreamModel)
    (A : AlgorithmFamily.{u} p) (ok : Correctness.{u}) : Prop :=
  ∃ c' : ℝ, 0 < c' ∧ ∃ n₀ : ℕ, 2 ≤ n₀ ∧
    ∀ (V : Type u) [Fintype V], n₀ ≤ Fintype.card V →
      ∀ ε : ℝ, 0 < ε → ε < 1 →
        FailureBound mode A ok V ε ((Fintype.card V : ℝ) ^ (-c'))

/-- The space and success classifiers of the graph-stream model, with exact specifications. -/
structure SemiStreamingGraphModel (p : ℕ) where
  semiStreaming : AlgorithmFamily.{u} p → (ℝ → ℝ) → Prop
  semiStreaming_spec : ∀ (A : AlgorithmFamily.{u} p) (factor : ℝ → ℝ),
    semiStreaming A factor ↔ HasSemiStreamingSpace A factor
  highProbability : StreamModel → AlgorithmFamily.{u} p → Correctness.{u} → Prop
  highProbability_spec : ∀ (mode : StreamModel) (A : AlgorithmFamily.{u} p) (ok : Correctness.{u}),
    highProbability mode A ok ↔ SucceedsWithHighProbability mode A ok

/-- **Semi-streaming graph model.** The missing model has the space and high-probability
classifiers specified above. The vertex type `V` is any finite type, with
`n = Fintype.card V` in both the machine's actual state size and all bounds. Insertion-only
streams contain each simple undirected edge once in arbitrary order. Random-order streams
use a uniform permutation, independent of algorithm coins. Dynamic updates are signed
unordered pairs of distinct vertices, with every prefix multiplicity in `{0, 1}` and
final graph `finalGraph`.

For a fixed positive pass count `p`, the machine reads the same order on every pass without
resetting its state. Its memory is `O(n log^c n * factor ε)` bits for absolute constants and
threshold, uniformly for `0 < ε < 1`; `factor` states all accuracy dependence explicitly.
High probability means failure at most `n ^ (-c')` for a fixed `c' > 0`, uniformly on valid
inputs for all sufficiently large `n`. Neither space nor high probability asserts the other.
Fresh independent coins are consumed and discarded; stored random choices count in the state.
The prerequisite's seed encodes the fresh coin tape, with access restricted by
`streamingImplementation`, rather than providing freely accessible stored randomness.

Sources: S. Assadi and A. Bernstein, *Towards a Unified Theory of Sparsification for Matching
Problems*, SOSA 2019, arXiv:1811.02009; A. Bernstein, *Improved Bounds for Matching in
Random-Order Streams*, ICALP 2020, arXiv:2005.00417. -/
def_wanted semiStreamingGraphModel (p : ℕ) : SemiStreamingGraphModel.{u} p

end MathlibExt.Probability.Streaming.Graph

end
