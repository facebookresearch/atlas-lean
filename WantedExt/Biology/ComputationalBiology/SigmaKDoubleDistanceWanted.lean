/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Rearrangement.DCJDistance
public import CSLibExt.Computability.Machines.MECWordRAM

/-!
# The complexity dichotomy for the sigma-k double distance

A genome on a fixed alphabet is represented by the matching of its gene extremities.
Unmatched extremities are telomeres. The duplicated input has two indexed copies of each
family; its labeling is fixed while choosing either matching on each lifted adjacency
square of the singular genome. In particular, the choices are **per adjacency**, not per
gene: switching one adjacency of a circular chromosome can concatenate its two copies.
Both copies of a singular telomere remain unmatched in the doubled genome.

Cunha, Lopes, Souza, Bohnenkämper, Braga and Stoye, *Closing the Complexity Gap of the
Double Distance Problem*, IEEE Transactions on Computational Biology and Bioinformatics 22
(2025), 2194–2205, doi:10.1109/tcbbio.2025.3590588; arXiv:2411.01691, Sections 2–5.
The decision problem has a bound on **twice** the distance, so half-integral values at
finite cutoffs are preserved.
-/

@[expose] public section

namespace Cslib.Bioinformatics.SigmaKDoubleDistance

open MetaMathlibExt.BitstringEncoding (bitDecode)
open MetaMathlibExt.Complexity.NPComplete.DCJMedian (IsGenome)
open WantedExt.Biology.ComputationalBiology.DCJDistanceWanted
  (IsCycleComponent IsOddPathComponent numCycles numOddPaths)

/-- A finite cutoff is indexed by $r$, meaning $k = 2(r + 1)$. The unbounded cutoff
is the double-cut-and-join case. -/
inductive Cutoff
  | finite (r : ℕ)
  | unbounded

/-- Restrictions on both inputs. The unrestricted case allows any mixture of linear and
circular chromosomes, including either pure case. -/
inductive Layout
  | linear
  | circular
  | unrestricted

/-- The family count in unary, then the undirected adjacency lists of the singular and the
duplicated genome. Family $g$ has extremities $2g$ and $2g+1$; the duplicated alphabet
uses gene indices $2g$ and $2g+1$ for its two copies. -/
abbrev InstanceData := List Bool × List (ℕ × ℕ) × List (ℕ × ℕ)

/-- The number of families in the singular genome, including genes with no adjacencies. -/
def familyCount (i : InstanceData) : ℕ := i.1.length

/-- The matching of the singular input. -/
def singular (i : InstanceData) : SimpleGraph (Fin (2 * familyCount i)) :=
  Cslib.Complexity.Karp.edgeGraph _ i.2.1

/-- The matching of the labeled duplicated input. -/
def duplicated (i : InstanceData) : SimpleGraph (Fin (2 * (2 * familyCount i))) :=
  Cslib.Complexity.Karp.edgeGraph _ i.2.2

/-- Join the head and tail of each gene. Chromosomes are the components after adding
these gene links to the adjacency matching. -/
def geneLinks (n : ℕ) : SimpleGraph (Fin (2 * n)) :=
  SimpleGraph.fromRel fun u v => u.val / 2 = v.val / 2

/-- An extremity without an incident adjacency is a telomere. -/
def IsTelomere {V : Type*} (G : SimpleGraph V) (v : V) : Prop := ¬ ∃ w, G.Adj v w

/-- A circular genome has no telomeres. In a linear genome each chromosome contains a
telomere. Neither condition requires any graph component to have more than one gene. -/
def HasLayout {n : ℕ} (layout : Layout) (G : SimpleGraph (Fin (2 * n))) : Prop :=
  match layout with
  | .linear => ∀ u, ∃ v, IsTelomere G v ∧ (G ⊔ geneLinks n).Reachable u v
  | .circular => ∀ u, ¬ IsTelomere G u
  | .unrestricted => True

/-- Each edge is listed in increasing order and at most once, with endpoints in range.
The list order is otherwise arbitrary. -/
def IsAdjacencyList (vertices : ℕ) (es : List (ℕ × ℕ)) : Prop :=
  es.Nodup ∧ ∀ e ∈ es, e.1 < e.2 ∧ e.2 < vertices

/-- The lists encode two genuine matchings in the specified chromosome class. -/
def WellFormed (layout : Layout) (i : InstanceData) : Prop :=
  (∀ b ∈ i.1, b = true) ∧
  IsAdjacencyList (2 * familyCount i) i.2.1 ∧
  IsAdjacencyList (4 * familyCount i) i.2.2 ∧
  IsGenome (singular i) ∧ IsGenome (duplicated i) ∧
  HasLayout layout (singular i) ∧ HasLayout layout (duplicated i)

/-- Forget the copy index of a raw extremity number, retaining its family and end. -/
def forgetCopyIndex (index : ℕ) : ℕ := 2 * (index / 4) + index % 2

/-- Forget the copy index, preserving the family and the head/tail index. -/
def forgetCopy {n : ℕ} (v : Fin (2 * (2 * n))) : Fin (2 * n) :=
  ⟨forgetCopyIndex v.val, by unfold forgetCopyIndex; have := v.isLt; omega⟩

/-- The two copies of a gene are consecutive in the labeled alphabet. Return `true`
for an extremity of the second copy. -/
def copyLabel {n : ℕ} (v : Fin (2 * (2 * n))) : Bool := v.val / 2 % 2 == 1

/-- A resolution chooses the parallel (`false`) or switched (`true`) pair of edges
of each lifted adjacency square. Choices at nonedges have no effect. -/
abbrev Resolution (n : ℕ) := Sym2 (Fin (2 * n)) → Bool

/-- Lift each singular adjacency to two disjoint edges according to the square's choice.
The definition does not link, or otherwise consume, copies of singular telomeres. -/
def resolved {n : ℕ} (G : SimpleGraph (Fin (2 * n))) (choose : Resolution n) :
    SimpleGraph (Fin (2 * (2 * n))) where
  Adj u v := G.Adj (forgetCopy u) (forgetCopy v) ∧
    (copyLabel u != copyLabel v) = choose s(forgetCopy u, forgetCopy v)
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, ?_⟩
    rw [← Sym2.eq_swap (a := forgetCopy u) (b := forgetCopy v)]
    have hcomm : (copyLabel v != copyLabel u) = (copyLabel u != copyLabel v) := by
      cases copyLabel u <;> cases copyLabel v <;> rfl
    exact hcomm.trans h.2⟩
  loopless := ⟨fun u h => G.loopless.irrefl (forgetCopy u) h.1⟩

/-- The cutoff for cycle lengths, without bound in the double-cut-and-join case. -/
def Cutoff.allowsCycle (k : Cutoff) (length : ℕ) : Prop :=
  match k with
  | .finite r => length ≤ 2 * (r + 1)
  | .unbounded => True

/-- The length bound on paths already known to have even edge count. At finite $k$,
the longest admitted path has length $k-2$. -/
def Cutoff.allowsPath (k : Cutoff) (length : ℕ) : Prop :=
  match k with
  | .finite r => length ≤ 2 * r
  | .unbounded => True

/-- Twice the sigma-k score of the alternating breakpoint graph of two matchings.
Use the existing DCJ component classes: a shared adjacency is a two-edge cycle;
a noncycle with an odd number of vertices is a path with an even number of edges.
This includes isolated common telomeres as paths of length zero. -/
noncomputable def twiceScore {n : ℕ} (k : Cutoff) (A B : SimpleGraph (Fin (2 * n))) : ℕ :=
  match k with
  | .unbounded => 2 * numCycles A B + numOddPaths A B
  | .finite r =>
    let vertices (K : (A ⊔ B).ConnectedComponent) :=
      Nat.card {v // (A ⊔ B).connectedComponentMk v = K}
    2 * Nat.card {K : (A ⊔ B).ConnectedComponent // IsCycleComponent A B K ∧
      (Cutoff.finite r).allowsCycle (vertices K)} +
    Nat.card {K : (A ⊔ B).ConnectedComponent // IsOddPathComponent A B K ∧
      (Cutoff.finite r).allowsPath (vertices K - 1)}

/-- **The σ_2 distance is the breakpoint distance, and the σ_k distance is nonincreasing in
$k$.** Let $A$ and $B$ be genomes on the same $N$ genes: simple graphs on the $2N$ extremities
`Fin (2 * N)` in which each extremity lies in at most one adjacency. Let $c_i$ and $p_j$ be the
numbers of cycles of length $i$ and of paths of length $j$ in their breakpoint graph, let
$\sigma_k = c_2 + c_4 + \dots + c_k + \frac12 (p_0 + p_2 + \dots + p_{k-2})$ for even $k \ge 2$,
let $\sigma_\infty$ be the total number of cycles plus half the number of paths of even length
(`twiceScore k A B` is $2\sigma_k$), and let $d_k(A, B) = N - \sigma_k$ be their σ_k distance.
Then:

1. $d_2(A, B) = N - |\mathcal A(A) \cap \mathcal A(B)| -
   \frac12 |\mathcal T(A) \cap \mathcal T(B)|$, the breakpoint distance, where
   $\mathcal A(A) \cap \mathcal A(B)$ is the set of adjacencies of both genomes and
   $\mathcal T(A) \cap \mathcal T(B)$ is the set of extremities that are telomeres of both;
2. $d_{k'}(A, B) \le d_k(A, B)$ for all even $k$ and $k'$ with $2 \le k \le k'$;
3. $d_\infty(A, B) \le d_k(A, B)$ for every even $k \ge 2$.

All three are stated for twice the distances, $2N - 2\sigma_k$, as integers; the finite cutoff
`.finite r` is $k = 2(r + 1)$.

Source: [L. Cunha, T. Lopes, U. Souza, L. Bohnenkämper, M. D. V. Braga and J. Stoye, *Closing the
complexity gap of the double distance problem* (§2.1, p. 4)][cunha2025closing]. -/
public theorem_wanted sigmaKDistance_breakpoint_and_antitone {N : ℕ}
    (A B : SimpleGraph (Fin (2 * N))) (hA : IsGenome A) (hB : IsGenome B) :
    2 * (N : ℤ) - twiceScore (.finite 0) A B =
        2 * (N : ℤ) - 2 * (Nat.card (A ⊓ B).edgeSet : ℤ) -
          (Nat.card {v // IsTelomere A v ∧ IsTelomere B v} : ℤ) ∧
      (∀ r r' : ℕ, r ≤ r' →
        2 * (N : ℤ) - twiceScore (.finite r') A B ≤ 2 * (N : ℤ) - twiceScore (.finite r) A B) ∧
      ∀ r : ℕ, 2 * (N : ℤ) - twiceScore .unbounded A B ≤ 2 * (N : ℤ) - twiceScore (.finite r) A B

/-- Twice the distance for a chosen resolution. There are twice as many genes after
whole-genome duplication. Using integers here avoids truncating a subtraction. -/
noncomputable def resolutionCost (k : Cutoff) (i : InstanceData)
    (choose : Resolution (familyCount i)) : ℤ :=
  4 * (familyCount i : ℤ) - twiceScore k (resolved (singular i) choose) (duplicated i)

/-- An optimal doubled distance is the cost of a resolution that is no worse than every
other resolution. This describes the value problem, not a decision language. -/
def IsOptimum (k : Cutoff) (i : InstanceData) (d : ℤ) : Prop :=
  (∃ choose, resolutionCost k i choose = d) ∧ ∀ choose, d ≤ resolutionCost k i choose

open Classical in
/-- Twice the breakpoint double-distance formula: subtract twice the common adjacency
multiplicity and the common telomere multiplicity from $4n$, where $n$ is the number of
families. The original adjacency of the singular input has multiplicity two; the
duplicated input is counted after forgetting labels. Each labeled telomere of the latter
contributes exactly when its unlabeled extremity is a telomere of the singular input. -/
noncomputable def twiceBreakpointFormula (i : InstanceData) : ℤ :=
  let unlabel (e : ℕ × ℕ) :=
    let a := forgetCopyIndex e.1
    let b := forgetCopyIndex e.2
    (min a b, max a b)
  let edges := i.2.2.map unlabel
  let adjacencies := (i.2.1.map fun e => min 2 (edges.count e)).sum
  let telomeres := Nat.card {v : Fin (2 * (2 * familyCount i)) //
    IsTelomere (singular i) (forgetCopy v) ∧ IsTelomere (duplicated i) v}
  4 * (familyCount i : ℤ) - 2 * (adjacencies : ℤ) - (telomeres : ℤ)

/-- **Breakpoint double distance.** At `k = 2`, the optimal cost is twice the closed
formula obtained from the multiset intersections of adjacency and telomere sets.
Source: Cunha et al., arXiv:2411.01691, Section 2.2 (breakpoint double distance). -/
public theorem_wanted breakpoint_formula (i : InstanceData) (hi : WellFormed .unrestricted i) :
    IsOptimum (.finite 0) i (twiceBreakpointFormula i)

open Classical in
/-- The threshold language over canonical bitstrings. Accept exactly well-formed inputs
with some resolution of cost at most the supplied bound. The bound is in half units.
Undecodable inputs, and those violating the requested layout, are rejected. -/
noncomputable def language (layout : Layout) (k : Cutoff) : Cslib.Complexity.DecisionProblem :=
  fun bits => match bitDecode (α := InstanceData × ℕ) bits with
    | none => false
    | some (i, bound) => decide (WellFormed layout i ∧
        ∃ choose, resolutionCost k i choose ≤ (bound : ℤ))

open Cslib.Computability.Machines.MECWordRAM in
/-- Read-only word-RAM input: the family count, the two adjacency-list lengths, and the
endpoints of the indexed singular or duplicated edge. Endpoint `0` or `1` selects its
first or second coordinate. Out-of-range reads return zero. The reused machine calls
these fields `rowCount` (families), `siteCount` and `depth` (list lengths), and `row`
and `allele` (the two lists' indexed edge endpoints). -/
def ramInput (i : InstanceData) : InputField → ℕ → ℕ → ℕ :=
  let a := i.2.1.toArray
  let b := i.2.2.toArray
  let endpoint (edges : Array (ℕ × ℕ)) (j p : ℕ) :=
    match edges[j]? with
    | none => 0
    | some e => if p = 0 then e.1 else if p = 1 then e.2 else 0
  fun field j p => match field with
    | .rowCount => familyCount i
    | .siteCount => a.size
    | .depth => b.size
    | .row => endpoint a j p
    | .allele => endpoint b j p

open Cslib.Computability.Machines.MECWordRAM in
/-- A fixed word-RAM program computes the optimal doubled distance in $O(n+1)$ steps on
valid inputs with $n$ families, using words of $\lfloor \log_2(4n+1) \rfloor + c$ bits and
random access to the two adjacency arrays. The output is register zero, and the program
must halt. This is not a linear-time assertion on the bit-level encoding of the decision
problem. -/
def HasLinearTimeAlgorithm (k : Cutoff) : Prop :=
  ∃ (program : List Instruction) (c C : ℕ), ∀ i, WellFormed .unrestricted i →
    let n := familyCount i
    let state := run (2 ^ (Nat.log2 (4 * n + 1) + c)) program (ramInput i) (C * (n + 1))
    state.halted = true ∧ IsOptimum k i (state.registers 0 : ℤ)

/-- **The linear-time cases.** For `k = 2, 4, 6`, the exact sigma-k double distance is
computable in linear time on a word RAM, with the linear bound measured in the number
of families of the valid singular/duplicated input pair. Cunha et al., arXiv:2411.01691,
Section 2.2, state linear time, citing the algorithms in their references 3 and 7.
That section does not specify a machine model or an input encoding, and does not prove
the particular word-RAM statement recorded here. -/
public theorem_wanted finite_small_linearTime (r : ℕ) (hr : r ≤ 2) :
    HasLinearTimeAlgorithm (.finite r)

/-- **The finite hard cases.** For each fixed even `k ≥ 8`, its threshold problem is
NP-complete when both input genomes are circular, when both are linear, and without a
layout restriction. Here `k = 2 * (r + 1)`. Source: Cunha et al., arXiv:2411.01691,
Theorems 1–2 and Corollary 1. -/
public theorem_wanted finite_large_npComplete (r : ℕ) (hr : 3 ≤ r) (layout : Layout) :
    Cslib.Complexity.NPComplete (language layout (.finite r))

/-- **The double-cut-and-join case.** Counting cycles and even paths of any length gives
an NP-complete threshold problem in both pure layouts and with no layout restriction.
Source: Cunha et al., arXiv:2411.01691, Section 5 and Theorem 3, including Tannier,
Zheng and Sankoff's antecedent for circular genomes (doi:10.1186/1471-2105-10-120). -/
public theorem_wanted unbounded_npComplete (layout : Layout) :
    Cslib.Complexity.NPComplete (language layout .unbounded)

end Cslib.Bioinformatics.SigmaKDoubleDistance
