/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Streaming.AMSSketch
public import MathlibExt.Probability.Streaming.Algorithm

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.List.Permutation
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Insertion-only turnstile streams

A turnstile stream over `[n]` is a sequence of updates `(iₜ, Δₜ) ∈ [n] × ℤ` acting on a
vector `x ∈ ℤⁿ`, initially zero, by `x_{iₜ} ← x_{iₜ} + Δₜ`. The stream is insertion-only if
every `Δₜ = +1`; then `x` is the frequency vector of the stream of elements `i₁, i₂, …`.
With `‖x‖₀ = |{i : xᵢ ≠ 0}|` and `‖x‖ₚᵖ = ∑ᵢ |xᵢ|ᵖ` for real `p > 0`, the insertion-only
case gives `‖x‖₀ = F₀`, the number of distinct elements, and `‖x‖ₚᵖ = Fₚ`, the `p`-th
frequency moment.

Sources: H. Jowhari, M. Sağlam and G. Tardos, "Tight Bounds for Lp Samplers, Finding
Duplicates in Streams, and Related Problems", PODS 2011, arXiv:1012.4889, Section 1
(notation); D. M. Kane, J. Nelson and D. P. Woodruff, "An Optimal Algorithm for the
Distinct Elements Problem", PODS 2010.

## Main definitions

- `MathlibExt.Probability.Streaming.frequencyVector`: the vector `x` obtained by applying
  a list of turnstile updates.
- `MathlibExt.Probability.Streaming.IsInsertionOnly`: the promise that every update is
  `Δₜ = +1`.
- `MathlibExt.Probability.Streaming.supportSize`: `‖x‖₀` of a frequency vector.
- `MathlibExt.Probability.Streaming.momentPow`: `‖x‖ₚᵖ` of a frequency vector for
  real `p`.

## Main results

- `MathlibExt.Probability.Streaming.insertionOnly_correspondence`: in the insertion-only
  case the frequency vector agrees with `MathlibExt.Probability.Streaming.AMS.freq`, its
  support size is the number of distinct elements, and its real-`p` moment is the
  corresponding frequency moment.
-/

universe u

@[expose] public section

namespace MathlibExt.Probability.Streaming

/-- **Frequency vector of a turnstile stream.** The vector `x ∈ ℤⁿ`, initially zero, obtained
from the updates `u = ((iₜ, Δₜ))ₜ` by `x_{iₜ} ← x_{iₜ} + Δₜ` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def frequencyVector {n : ℕ} (u : List (Fin n × ℤ)) : Fin n → ℤ :=
  u.foldl (fun (x : Fin n → ℤ) (p : Fin n × ℤ) =>
    Function.update x p.1 (x p.1 + p.2)) 0

/-- **Insertion-only stream.** Every update is `Δₜ = +1` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def IsInsertionOnly {n : ℕ} (u : List (Fin n × ℤ)) : Prop :=
  ∀ p ∈ u, p.2 = 1

/-- **Support size.** `‖x‖₀ = |{i : xᵢ ≠ 0}|` (H. Jowhari, M. Sağlam and
G. Tardos, PODS 2011, arXiv:1012.4889, Section 1). -/
def supportSize {n : ℕ} (x : Fin n → ℤ) : ℕ :=
  (Finset.univ.filter fun i => x i ≠ 0).card

/-- **Moment.** For an integer vector `x` of length `n` and a real exponent `p`, sum `|xᵢ|ᵖ` over
all coordinates, taking `a⁰ = 1` even for `a = 0`, and `0ᵖ = 0` for `p ≠ 0`. At `p = 0` this counts
every coordinate, not just the nonzero ones. Jowhari, Sağlam and Tardos (PODS 2011, arXiv:1012.4889,
§1, Definition 1) use the norm-power `‖x‖ₚᵖ` for `p > 0`; their sampler at zero samples uniformly
from the nonzero coordinates. -/
noncomputable def momentPow {n : ℕ} (x : Fin n → ℤ) (p : ℝ) : ℝ :=
  ∑ i, |(x i : ℝ)| ^ p

/-- Folding the turnstile updates of an insertion-only stream adds one per occurrence:
starting from any vector `x₀`, the `i`-th coordinate grows by the multiplicity of `i` in
the stream of elements. By induction on the updates, using that each one is `+1`. -/
private theorem foldl_eq_add_count {n : ℕ} (x₀ : Fin n → ℤ) (u : List (Fin n × ℤ))
    (hins : IsInsertionOnly u) (i : Fin n) :
    u.foldl (fun (x : Fin n → ℤ) (p : Fin n × ℤ) =>
      Function.update x p.1 (x p.1 + p.2)) x₀ i
      = x₀ i + ((u.map Prod.fst).count i : ℤ) := by
  induction u generalizing x₀ with
  | nil => simp
  | cons p u ih =>
    have hp2 : p.2 = 1 := hins p List.mem_cons_self
    have hrest : IsInsertionOnly u := fun q hq => hins q (List.mem_cons_of_mem p hq)
    simp only [List.foldl_cons, List.map_cons]
    rw [ih _ hrest]
    by_cases h : i = p.1
    · subst h
      simp only [Function.update_self, List.count_cons_self, hp2, Nat.cast_add, Nat.cast_one]
      ring
    · rw [Function.update_of_ne h, List.count_cons_of_ne (Ne.symm h)]

/-- The frequency vector of an insertion-only stream counts occurrences: each coordinate of
`MathlibExt.Probability.Streaming.frequencyVector` is the multiplicity of that element in
the stream of elements. This is the fold lemma above starting from the zero vector. -/
private theorem frequencyVector_eq_count {n : ℕ} (u : List (Fin n × ℤ))
    (hins : IsInsertionOnly u) (i : Fin n) :
    frequencyVector u i = ((u.map Prod.fst).count i : ℤ) := by
  have h := foldl_eq_add_count 0 u hins i
  simpa [frequencyVector] using h

/-- **Insertion-only correspondence.** Let `u` be an insertion-only turnstile stream over
`[n]` and `p > 0` real. Then the frequency vector `x` of `u` is the frequency vector of the
stream of elements: each coordinate agrees with `AMS.freq`; its support size `‖x‖₀` is
`F₀`, the number of distinct elements; and `‖x‖ₚᵖ` is `Fₚ`, the real-exponent frequency
moment `∑ i, (freq i) ^ p` (H. Jowhari, M. Sağlam and G. Tardos, PODS 2011,
arXiv:1012.4889, Section 1, notation; the distinct-elements case is D. M. Kane, J. Nelson
and D. P. Woodruff, PODS 2010). -/
public theorem insertionOnly_correspondence {n : ℕ} {p : ℝ} (hp : 0 < p)
    (u : List (Fin n × ℤ)) (hins : IsInsertionOnly u) :
    (∀ i : Fin n, (frequencyVector u i : ℝ) = AMS.freq (u.map Prod.fst) i) ∧
      supportSize (frequencyVector u) = (u.map Prod.fst).toFinset.card ∧
      momentPow (frequencyVector u) p = ∑ i, (AMS.freq (u.map Prod.fst) i) ^ p := by
  -- The equalities below hold for every real `p`; `hp` is part of the interface.
  have _ := hp
  have hcount : ∀ i : Fin n, frequencyVector u i = ((u.map Prod.fst).count i : ℤ) :=
    fun i => frequencyVector_eq_count u hins i
  have hcoord : ∀ i : Fin n, (frequencyVector u i : ℝ) = AMS.freq (u.map Prod.fst) i := by
    intro i
    simp only [hcount i, AMS.freq, Int.cast_natCast]
  have hnonneg : ∀ i : Fin n, (0 : ℝ) ≤ (frequencyVector u i : ℝ) := by
    intro i
    rw [hcount i]
    exact_mod_cast Nat.zero_le _
  refine ⟨hcoord, ?_, ?_⟩
  · have hset : Finset.univ.filter (fun i => frequencyVector u i ≠ 0)
        = (u.map Prod.fst).toFinset := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset, hcount i,
        ne_eq, Int.natCast_eq_zero, ← Nat.pos_iff_ne_zero, List.count_pos_iff]
    simpa [supportSize] using congrArg Finset.card hset
  · simp only [momentPow]
    apply Finset.sum_congr rfl
    intro i _
    rw [← hcoord i, abs_of_nonneg (hnonneg i)]

end MathlibExt.Probability.Streaming

/-! ### Semi-streaming graph algorithms -/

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
  /-- Initialize the charged state using the first fresh block of coins. -/
  init : Fin (2 ^ b) → Fin (2 ^ s)
  /-- Read one marker or update, with its pass number and a fresh coin block. -/
  step : Fin p → Fin (2 ^ s) → Option α → Fin (2 ^ b) → Fin (2 ^ s)
  /-- Decode the numerical answer from the final charged state. -/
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
  /-- Number of retained state bits at the stated vertex count and accuracy. -/
  stateBits : ℕ → ℝ → ℕ
  /-- Fresh random bits per instruction at this input size and accuracy. -/
  coinBits : ℕ → ℝ → ℕ
  /-- The pass machine using these state and coin budgets. -/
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

/-- The three graph-stream models: insertion-only, dynamic (insertions and deletions) and
random-order. -/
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

end MathlibExt.Probability.Streaming.Graph

namespace MathlibExt.Probability.Streaming.Graph

variable {V : Type*}

open scoped Classical in
private theorem multiplicity_append_one (l : List (Update V)) (u : Update V) (e : Sym2 V) :
    multiplicity (l ++ [u]) e = multiplicity l e +
      (if u.1.val = e then if u.2 then 1 else -1 else 0) := by
  classical
  simp [multiplicity]

/-- **Graph edge multiplicities are coordinates of the turnstile frequency vector.**
Give the unordered non-loop edges distinct coordinate labels. Translating each graph update
into a signed unit update gives at each labelled coordinate exactly the graph multiplicity,
even for histories that do not satisfy the simple-graph promise.

Source: Ahn, Guha and McGregor, [§1, PDF p. 2](https://mcgregor-andrew.github.io/files/papers/12-pods1.pdf#page=2),
for cancellation of insertions by deletions. The coordinate identity for this encoding is
proved here. -/
theorem frequencyVector_edgeUpdates {n : ℕ} (index : Edge V ↪ Fin n) (l : List (Update V))
    (e : Edge V) :
    frequencyVector (l.map fun u ↦ (index u.1, if u.2 then (1 : ℤ) else -1)) (index e) =
      multiplicity l e.val := by
  classical
  induction l using List.reverseRecOn with
  | nil => simp [frequencyVector, multiplicity]
  | append_singleton l u ih =>
    rw [multiplicity_append_one]
    simp only [List.map_append, List.map_cons, List.map_nil, frequencyVector, List.foldl_append,
      List.foldl_cons, List.foldl_nil] at ih ⊢
    by_cases h : u.1 = e
    · simp [h, ih]
    · have hv := Subtype.val_injective.ne h
      simp [Function.update_of_ne (index.injective.ne h).symm, hv, ih]

/-- **Legal insertions and deletions in a simple graph stream.**
An update may be appended to a valid history exactly when it inserts an absent edge or deletes
an edge currently present. No test on any other pair is needed; the prefix condition is not
merely a condition on final multiplicities.

Source: Ahn, Guha and McGregor, [§1, “Dynamic Graph Streams,” PDF p. 2](https://mcgregor-andrew.github.io/files/papers/12-pods1.pdf#page=2),
for inserted and removed edges. The equivalence for the zero-or-one prefix convention
is proved here. -/
theorem isDynamic_append_iff (l : List (Update V)) (u : Update V) :
    IsDynamic (l ++ [u]) ↔ IsDynamic l ∧ multiplicity l u.1.val = (if u.2 then 0 else 1) := by
  classical
  constructor
  · intro h
    have pre : IsDynamic l := by
      intro k hk e
      simpa only [List.take_append_of_le_length hk] using h k (by simp; omega) e
    refine ⟨pre, ?_⟩
    have old := pre l.length le_rfl u.1.val
    have new := h (l ++ [u]).length le_rfl u.1.val
    simp only [List.take_length] at old new
    rw [multiplicity_append_one, ite_eq_left rfl] at new
    cases hb : u.2 <;> simp [hb] at * <;> omega
  · rintro ⟨pre, ok⟩ k hk e
    by_cases h : k ≤ l.length
    · rw [List.take_append_of_le_length h]; exact pre k h e
    · have full : k = (l ++ [u]).length := by simp at hk ⊢; omega
      rw [full, List.take_length, multiplicity_append_one]
      by_cases eq : u.1.val = e
      · subst e; cases hb : u.2 <;> simp [hb] at ok ⊢ <;> omega
      · simpa [eq] using pre l.length le_rfl e

private theorem multiplicity_insertions (l : List (Edge V)) (e : Sym2 V) [DecidableEq (Sym2 V)] :
    multiplicity (l.map (fun a ↦ (a, true))) e = ((l.map Subtype.val).count e : ℕ) := by
  induction l with
  | nil => simp [multiplicity]
  | cons a l ih =>
    simp only [List.map_cons, multiplicity, List.sum_cons] at ih ⊢
    rw [ih]; by_cases h : a.val = e <;> simp [h, add_comm]

/-- **An insertion-only listing is a valid dynamic stream of the same graph.**
Reading each graph edge once as a positive update preserves simple-graph multiplicities at
all prefixes and recovers precisely the input graph, independently of the listing order.

Source: Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2), for an edge
listing; Ahn, Guha and McGregor, [§1, PDF p. 2](https://mcgregor-andrew.github.io/files/papers/12-pods1.pdf#page=2),
for updates. The inclusion between the two formal stream models is proved here. -/
theorem IsInsertionOnly.dynamic_and_finalGraph {G : SimpleGraph V} {l : List (Edge V)}
    (hl : IsInsertionOnly G l) :
    IsDynamic (l.map (fun e ↦ (e, true))) ∧ finalGraph (l.map (fun e ↦ (e, true))) = G := by
  classical
  have count (s : List (Edge V)) (hs : s.Nodup) (e : Sym2 V) :
      multiplicity (s.map (fun a ↦ (a, true))) e = (if e ∈ s.map Subtype.val then 1 else 0) := by
    rw [multiplicity_insertions]
    split_ifs with h
    · exact_mod_cast List.count_eq_one_of_mem (hs.map Subtype.val_injective) h
    · exact_mod_cast List.count_eq_zero_of_not_mem h
  refine ⟨?_, ?_⟩
  · intro k _ e
    rw [← List.map_take, count _ ((List.take_sublist k l).nodup hl.1)]; split <;> simp
  · ext v w
    rw [finalGraph, SimpleGraph.fromEdgeSet_adj]
    simp only [Set.mem_ofPred_eq, count l hl.1]
    constructor
    · rintro ⟨h, _⟩
      split_ifs at h with hmem
      · obtain ⟨a, ha, eq⟩ := List.mem_map.mp hmem
        exact G.mem_edgeSet.mp (eq ▸ (hl.2 a).mp ha)
      · contradiction
    · intro adj
      let e : Edge V := ⟨s(v, w), G.not_isDiag_of_mem_edgeSet (G.mem_edgeSet.mpr adj)⟩
      have he : e ∈ l := (hl.2 e).mpr (G.mem_edgeSet.mpr adj)
      exact ⟨ite_eq_left (List.mem_map.mpr ⟨e, he, rfl⟩), adj.ne⟩

private theorem enum_ok [Fintype V] (G : SimpleGraph V) :
    IsInsertionOnly G (edgeEnumeration G) := by
  classical
  constructor
  · exact G.edgeFinset.attach.nodup_toList.map
      (fun _ _ h ↦ Subtype.ext (congrArg (fun e : Edge V ↦ e.val) h))
  · intro e
    simp only [edgeEnumeration, List.mem_map, Finset.mem_toList, Finset.mem_attach, true_and]
    constructor
    · rintro ⟨a, rfl⟩; exact G.mem_edgeFinset.mp a.property
    · intro h; exact ⟨⟨e.val, G.mem_edgeFinset.mpr h⟩, rfl⟩

/-- **Every pass reads the original stream in the same order.**
In a $p$-pass execution on $m$ updates, the schedule has $p(m+1)$ positions. Selecting the
positions of any one pass gives exactly its start marker followed by the original updates,
including when the update stream is empty.

Source: Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2), for the
single-pass input model. The fixed-pass schedule and its exact marker count are verified here. -/
theorem passInputs_spec {α : Type*} (p : ℕ) (l : List α) :
    (passInputs p l).length = p * (l.length + 1) ∧ ∀ i : Fin p,
      (passInputs p l).filterMap (fun x ↦ if x.1 = i then some x.2 else none) =
        none :: l.map some := by
  constructor
  · simp [passInputs, List.length_flatMap, List.sum_replicate]
  · intro i
    let row := none :: l.map some
    have select (j : Fin p) : ((row.map fun x ↦ (j, x)).filterMap
        (fun x ↦ if x.1 = i then some x.2 else none)) = if j = i then row else [] := by
      by_cases h : j = i <;> simp [List.filterMap_map, h]
    have single (js : List (Fin p)) (nd : js.Nodup) :
        js.flatMap (fun j ↦ if j = i then row else []) = if i ∈ js then row else [] := by
      induction js with
      | nil => simp
      | cons j js ih =>
        obtain ⟨hj, rest⟩ := List.nodup_cons.mp nd
        by_cases h : j = i
        · subst j; simp [ih rest, hj]
        · simp [h, ih rest, Ne.symm h]
    change ((List.finRange p).flatMap (fun j ↦ row.map (fun x ↦ (j, x)))).filterMap _ = row
    simp only [List.filterMap_flatMap, select, single _ (List.nodup_finRange p),
      List.mem_finRange, ite_true]

/-- **Random-order support is exactly the set of valid insertion orders.**
The enumeration of all edge permutations contains each valid insertion-only listing exactly
once, including the sole empty listing for an edgeless graph.

Source: Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2), for uniformly
random order; the duplicate-free enumeration is the realization used here. -/
theorem insertion_orders [Fintype V] (G : SimpleGraph V) :
    (edgeEnumeration G).permutations.Nodup ∧
      ∀ l, l ∈ (edgeEnumeration G).permutations ↔ IsInsertionOnly G l := by
  have h := enum_ok G
  refine ⟨List.nodup_permutations _ h.1, fun l ↦ ?_⟩
  rw [List.mem_permutations]
  exact ⟨fun p ↦ ⟨p.nodup_iff.mpr h.1, fun e ↦ p.mem_iff.trans (h.2 e)⟩,
    fun Hl ↦ (List.perm_ext_iff_of_nodup Hl.1 h.1).mpr fun e ↦ (Hl.2 e).trans (h.2 e).symm⟩

/-- **The random-order failure average does not depend on the starting edge listing.**
For any valid insertion-only listing of a finite simple graph, average the machine's coin
failure over the permutations of that list. This gives the same failure probability, with
one term per order and denominator the factorial of the edge count, even for zero edges.

Source: Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2), for the uniform
edge order. Enumeration independence for the separate coin average is proved here. -/
theorem randomOrderFailure_eq [Fintype V] {p s b : ℕ} (A : PassAlgorithm (Update V) p s b)
    {G : SimpleGraph V} {l : List (Edge V)} (valid : IsInsertionOnly G l) (ok : ℝ → Prop) :
    randomOrderFailure A G ok =
      (l.permutations.map fun ls ↦ failureProbability A (ls.map fun e ↦ (e, true)) ok).sum /
        (l.length.factorial : ℝ) := by
  have perm := List.perm_of_mem_permutations ((insertion_orders G).2 l |>.mpr valid)
  rw [randomOrderFailure, perm.length_eq, (perm.permutations.map _).sum_eq]


/-- **Number of failing coin tapes for a fixed stream.**
Count the finite tapes on which the machine fails on the scheduled passes. Slot zero is for
initialization; every pass marker and every update position has its own subsequent coin block.

Source: Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2), for the
semi-streaming model. The explicit fresh-block tape accounting is used here. -/
noncomputable def failingTapes {α : Type*} {p s b : ℕ} (A : PassAlgorithm α p s b)
    (l : List α) (ok : ℝ → Prop) : ℕ := by
  classical
  let inputs := passInputs p l
  exact (Finset.univ.filter (fun tape : Fin (inputs.length + 1) → Fin (2 ^ b) ↦
    ¬ ok ((streamingImplementation A inputs.length).output tape
      (inputs.mapIdx fun j a ↦ (a, j))))).card

/-- **Random-order failure is a single uniform count of bad order–tape pairs.**
For an $m$-edge input there are $m!$ orders, each with the same $(2^b)^{p(m+1)+1}$ tapes
for $p$ passes and $b$ fresh bits per transition or initialization. The failure numerator is
the sum of the actual bad-tape counts over those orders. No conditioning of the coins on the
order is permitted, and the denominator remains nonzero for an edgeless graph.

Source: Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2), for uniformly
random edge order. The joint count in this fixed-pass fresh-coin model is proved here. -/
theorem randomOrderFailure_joint [Fintype V] {p s b : ℕ} (A : PassAlgorithm (Update V) p s b)
    {G : SimpleGraph V} {l : List (Edge V)} (valid : IsInsertionOnly G l) (ok : ℝ → Prop) :
    let m := l.length
    let bad := l.permutations.map (fun es ↦ failingTapes A (es.map fun e ↦ (e, true)) ok)
    randomOrderFailure A G ok =
      (bad.sum : ℝ) / (m.factorial * ((2 : ℝ) ^ b) ^ (p * (m + 1) + 1)) := by
  rw [randomOrderFailure_eq A valid]
  let mass (es : List (Edge V)) := failingTapes A (es.map fun e ↦ (e, true)) ok
  let D := ((2 : ℝ) ^ b) ^ (p * (l.length + 1) + 1)
  have fixed (es : List (Edge V)) (h : es ∈ l.permutations) :
      failureProbability A (es.map (fun e ↦ (e, true))) ok = (mass es : ℝ) * D⁻¹ := by
    unfold failureProbability StreamingAlgorithm.failProb
    dsimp only
    change (mass es : ℝ) / (Fintype.card (_ → Fin (2 ^ b)) : ℝ) = _
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, (passInputs_spec p _).1,
      List.length_map, (List.perm_of_mem_permutations h).length_eq]
    simp [D, div_eq_mul_inv]
  dsimp only
  rw [List.map_congr_left fixed, List.sum_map_mul_right, Nat.cast_list_sum, List.map_map]
  change ((l.permutations.map (fun es ↦ (mass es : ℝ))).sum * D⁻¹) / _ = _
  rw [← div_eq_mul_inv, div_div]; simp [D, mass, Function.comp_def, mul_comm]

/-- **A fixed edge order can cost a factorial factor in failure probability.**
For a fixed valid order of a graph with $m$ edges the coin failure probability is at most
$m!$ times the failure probability in uniform random order. The factorial cannot in general
be dropped: correctness on average does not imply the same bound for every order.

Source: Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2), for the input
model. The factorial loss from singling out one term in the average is derived here. -/
theorem failure_le_factorial_mul_randomOrder [Fintype V] {p s b : ℕ}
    (A : PassAlgorithm (Update V) p s b) {G : SimpleGraph V} {l : List (Edge V)}
    (valid : IsInsertionOnly G l) (ok : ℝ → Prop) :
    failureProbability A (l.map fun e ↦ (e, true)) ok ≤
      l.length.factorial * randomOrderFailure A G ok := by
  rw [randomOrderFailure_eq A valid, mul_comm (l.length.factorial : ℝ),
    div_mul_cancel₀ _ (by exact_mod_cast l.length.factorial_ne_zero)]
  apply List.single_le_sum
  · intro x hx
    obtain ⟨ls, _, rfl⟩ := List.mem_map.mp hx
    unfold failureProbability StreamingAlgorithm.failProb
    positivity
  · exact List.mem_map.mpr ⟨l, List.mem_permutations.mpr (.refl _), rfl⟩

private theorem randomOrderFailure_le [Fintype V] {p s b : ℕ} (A : PassAlgorithm (Update V) p s b)
    (G : SimpleGraph V) (ok : ℝ → Prop) (δ : ℝ)
    (h : ∀ l, IsInsertionOnly G l → failureProbability A (l.map fun e ↦ (e, true)) ok ≤ δ) :
    randomOrderFailure A G ok ≤ δ := by
  rw [randomOrderFailure, div_le_iff₀ (by exact_mod_cast Nat.factorial_pos _)]
  have bnd := List.sum_le_sum (f := fun l : List (Edge V) ↦
    failureProbability A (l.map fun e ↦ (e, true)) ok) (g := Function.const _ δ)
    (fun l hl ↦ h l (((insertion_orders G).2 l).mp hl))
  simpa only [List.map_const, List.sum_replicate, List.length_permutations, nsmul_eq_mul,
    mul_comm δ] using bnd

/-- **Failure guarantees transfer from dynamic to arbitrary insertion order to random order.**
Fix a finite vertex set, a pass count, a machine family, a graph-output correctness predicate,
an accuracy parameter and a failure bound. A guarantee on all valid dynamic streams holds on
every insertion-only listing; a guarantee on every listing holds in the independent uniform
random-order model. Neither implication changes the machine, its passes or its error bound.

Source: Ahn, Guha and McGregor, [§1, PDF p. 2](https://mcgregor-andrew.github.io/files/papers/12-pods1.pdf#page=2),
for dynamic streams; Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2),
for adversarial and random order. The comparisons for this fixed-pass machine are proved here. -/
theorem failureBound_models {p : ℕ} (A : AlgorithmFamily.{u} p) (ok : Correctness.{u})
    (V : Type u) [Fintype V] (ε δ : ℝ) :
    (FailureBound .dynamic A ok V ε δ → FailureBound .insertionOnly A ok V ε δ) ∧
      (FailureBound .insertionOnly A ok V ε δ → FailureBound .randomOrder A ok V ε δ) := by
  constructor
  · intro h G l hl
    obtain ⟨hd, he⟩ := hl.dynamic_and_finalGraph
    simpa only [he] using h _ hd
  · intro h G
    exact randomOrderFailure_le _ G _ _ (h G)

/-- **Semi-streaming simple graphs in dynamic, insertion-only and random order.**
For a fixed positive pass count and a family using near-linear state space with stated
accuracy dependence, a high-probability dynamic guarantee transfers to adversarial insertion
order, and that guarantee transfers to uniform random order. Insertion-only streams list each
edge once; dynamic streams must have zero-or-one multiplicities at every prefix. Random orders
are averaged separately from the fresh coins. The same machine and space bound work throughout.

Source: Bernstein, [§1, pp. 1–2](https://arxiv.org/pdf/2005.00417v1#page=2), for semi-streaming
space and random order; Ahn, Guha and McGregor, [§1, PDF p. 2](https://mcgregor-andrew.github.io/files/papers/12-pods1.pdf#page=2),
for insertions and deletions. The fixed-pass transfer of the same high-probability witnesses
is derived here. -/
theorem semiStreaming_model_transfer {p : ℕ} (A : AlgorithmFamily.{u} p) (factor : ℝ → ℝ)
    (ok : Correctness.{u}) (space : HasSemiStreamingSpace A factor) :
    SucceedsWithHighProbability .dynamic A ok →
      ∃ C : ℝ, 0 < C ∧ ∃ d n₀ : ℕ, 2 ≤ n₀ ∧ ∃ a : ℝ, 0 < a ∧
        ∀ (V : Type u) [Fintype V], n₀ ≤ Fintype.card V → ∀ ε : ℝ, 0 < ε → ε < 1 →
          (A.stateBits (Fintype.card V) ε : ℝ) ≤
              C * Fintype.card V * (Real.log (Fintype.card V)) ^ d * factor ε ∧
            ∀ mode, FailureBound mode A ok V ε ((Fintype.card V : ℝ) ^ (-a)) := by
  obtain ⟨_, _, C, hC, d, ns, hns, hs⟩ := space
  rintro ⟨a, ha, ne, _, he⟩
  refine ⟨C, hC, d, max ns ne, hns.trans (le_max_left ..), a, ha, ?_⟩
  intro V _ hn ε hε hε'
  have dynamic := he V ((le_max_right ..).trans hn) ε hε hε'
  have transfer := failureBound_models A ok V ε ((Fintype.card V : ℝ) ^ (-a))
  exact ⟨hs V ((le_max_left ..).trans hn) ε hε hε', fun
    | .dynamic => dynamic
    | .insertionOnly => transfer.1 dynamic
    | .randomOrder => transfer.2 (transfer.1 dynamic)⟩

end MathlibExt.Probability.Streaming.Graph
