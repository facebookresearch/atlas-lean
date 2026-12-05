/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Data.Set.Card
public import Mathlib.InformationTheory.Hamming
public import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.LinearCombination
import MathlibExt.LinearAlgebra.Matrix.TracePowClosedWalks

/-!
# Combinatory sequence-to-shape maps and their large preimages

Jin, Qin and Reidys model the folding of a molecule with `n` nucleotides by a combinatory map.
Sequences are maps `v : Fin n → Letter` from the positions to the abstract alphabet
`𝒜 = {A, B, C, D}`; they are the vertices of the generalized `n`-cube `Q₄ⁿ` (`sequenceSpace`),
whose edges join the sequences at Hamming distance `1`. A symmetric irreflexive relation `R` on
`𝒜`, recorded as a simple graph, is a pairing relation (`IsPairingRelation`) when `(x, y)` and
`(y, z)` related with `x ≠ z` never have `(x, z)` related as well. A base graph `H` on the
positions says which positions may interact: the shape `H_R(v)` (`shape`) keeps the edges
`{i, k}` of `H` whose letters `v i` and `v k` are related, and the combinatory map `ϑ_H`
(`combinatoryMap`) sends each sequence to its shape. The main case uses the relation `R†`, the
path `A - B - D - C` (`pairingDagger`), and the base graph `𝓗` (`cycleBaseGraph σ`): the cycle
`σ 0, σ 1, …, σ (m - 1)` through `m = 2 ⌊n / 2⌋` positions given by an injection `σ`, which
leaves one position isolated when `n` is odd.

Positions are numbered `0, …, n - 1`, where the source numbers them `1, …, n`.

## Main definitions

* `Letter`: the alphabet `𝒜`.
* `sequenceSpace n`: the generalized `n`-cube `Q₄ⁿ`.
* `IsPairingRelation R`: `R` is a pairing relation.
* `shape R H v`: the shape `H_R(v)` of the sequence `v`.
* `combinatoryMap R H`: the combinatory map `ϑ_H`, onto the set of shapes.
* `pairingDagger`: the pairing relation `R†`.
* `cycleBaseGraph σ`: the base graph `𝓗`.

## Main results

* `isPairingRelation_iff_isBipartite`: a symmetric irreflexive relation on `𝒜` is a pairing
  relation if and only if it is a bipartite graph.
* `shape_isGreatest`: for every symmetric irreflexive relation `R`, base graph `H` and sequence
  `v`, the shape `H_R(v)` is the largest subgraph of `H` whose edges all join related letters
  of `v`.
* `isBipartite_shape` (Lemma 1 (a)): for every pairing relation, base graph and sequence, the
  shape is bipartite.
* `exists_shape_adj_iff_of_isBipartite_induce` (Lemma 1 (b)): for `R†`, every base graph `H`
  and every set `M` of positions whose induced subgraph `H[M]` is bipartite, some shape has
  exactly the edges of `H` with both ends in `M`.
* `exists_shape_eq_of_le_cycleBaseGraph` (Lemma 1 (c)): for `R†` and every cycle base graph `𝓗`,
  every subgraph of `𝓗` is a shape.
* `sqrt_two_pow_le_ncard_shapes_large_preimage` (Lemma 2): for `R†`, every cycle base graph `𝓗`
  and `n ≥ 1`, at least `√2 ^ (n - 1)` shapes have at least `2 (μ₊ⁿ + μ₋ⁿ)` sequences in their
  preimage, where `μ± = (1 ± √5) / 2` are `Real.goldenRatio` and `Real.goldenConj`.

## Implementation notes

Lemma 1 (c) is proved with an explicit sequence. For the whole cycle the letters `A` and `B`
alternate. Otherwise the sequence starts with `A` right after a cycle edge missing from the
subgraph, and each next letter is related to the previous one exactly when the edge between them
is in the subgraph, chosen among `A ↦ B, D`, `B ↦ D, C`, `D ↦ C, D` and `C ↦ D, C`; it ends on `C`
or `D`, which is unrelated to `A`. Lemma 2 follows the source. For `M ⊆ {0, …, ⌊n/2⌋ - 1}` the
shape `S_M` is `𝓗` without the edges at the positions `σ (2h)`, `h ∈ M`; exchanging `A ↔ B`
and `C ↔ D` at these positions maps the preimage of `𝓗` injectively into that of `S_M`; and on a
cycle of even length `2k ≥ 2` the preimage of the whole cycle has `tr (T ^ (2k))` elements, where
`T` is the zero-one matrix of `R†` (`Matrix.card_cyclic_rel_eq_trace_pow`), which is
`2 (μ₊^(2k) + μ₋^(2k))` since `T ^ 4 + 1 = 3 T ^ 2`. For odd `n` the isolated position multiplies
the count by `4`, and `4 (μ₊^(n-1) + μ₋^(n-1)) ≥ μ₊ⁿ + μ₋ⁿ`. Lemma 2 needs `n ≥ 1`: for `n = 0`
there is one sequence, and `2 (μ₊⁰ + μ₋⁰) = 4`.

## References

* E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
  arXiv:0706.0760v2 (2007), Sections 2 and 3, with the proofs of Lemmas 1 and 2 in Section 5.
-/

@[expose] public section

open SimpleGraph

namespace Domains.Biology.ComputationalBiology.CombinatoryMaps

/-- **Alphabet of combinatory maps.** The abstract alphabet
$\mathcal A = \{\mathbf A, \mathbf B, \mathbf C, \mathbf D\}$ of four nucleotides over which
combinatory sequence-to-shape maps are built.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2. -/
inductive Letter where
  | A
  | B
  | C
  | D
  deriving DecidableEq, Repr

instance : Fintype Letter where
  elems := {.A, .B, .C, .D}
  complete x := by cases x <;> decide

-- The alphabet has four letters.
theorem card_letter : Fintype.card Letter = 4 := rfl

variable {n : ℕ}

/-- **Generalized $n$-cube of combinatory maps.** The generalized $n$-cube $Q_4^n$ is the graph on
the sequences of $n$ letters, the maps $v$ from the positions $\{0, \dots, n - 1\}$ to the
alphabet $\mathcal A$, in which two sequences are adjacent when they differ in exactly one
position, that is, when their Hamming distance is $1$. Jin, Qin and Reidys write a sequence as
$(x_1, \dots, x_n)$, numbering the positions from $1$.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2. -/
def sequenceSpace (n : ℕ) : SimpleGraph (Fin n → Letter) where
  Adj v w := hammingDist v w = 1
  symm := ⟨fun v w h => by rwa [hammingDist_comm]⟩
  loopless := ⟨fun v h => by simp at h⟩

instance : DecidableRel (sequenceSpace n).Adj := fun v w =>
  inferInstanceAs (Decidable (hammingDist v w = 1))

/-- **Pairing relation of combinatory maps.** A relation
$\mathcal R \subseteq \mathcal A \times \mathcal A$ that is symmetric and irreflexive is a simple
graph on the alphabet, in which $x$ and $y$ are adjacent when $(x, y) \in \mathcal R$. Such a
relation is a *pairing relation* when, moreover, $(x, y) \in \mathcal R$, $(y, z) \in \mathcal R$
and $x \ne z$ imply $(x, z) \notin \mathcal R$.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2, conditions (2.1)–(2.3). -/
def IsPairingRelation (R : SimpleGraph Letter) : Prop :=
  ∀ ⦃x y z : Letter⦄, x ≠ z → R.Adj x y → R.Adj y z → ¬R.Adj x z

/-- **Shape of a sequence under a combinatory map.** Let $\mathcal R$ be a symmetric irreflexive
relation on the alphabet, given as a simple graph, and let $H$, the base graph, be a graph on the
positions. The shape $H_{\mathcal R}(v)$ of a sequence $v$ is the graph on the positions whose
edges are the edges $\{i, k\}$ of $H$ with $(v_i, v_k) \in \mathcal R$.

Jin, Qin and Reidys define shapes for pairing relations $\mathcal R$.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2, equation (2.4). -/
def shape (R : SimpleGraph Letter) (H : SimpleGraph (Fin n)) (v : Fin n → Letter) :
    SimpleGraph (Fin n) :=
  H ⊓ R.comap v

instance (R : SimpleGraph Letter) [DecidableRel R.Adj] (H : SimpleGraph (Fin n))
    [DecidableRel H.Adj] (v : Fin n → Letter) : DecidableRel (shape R H v).Adj :=
  inferInstanceAs (DecidableRel (H ⊓ R.comap v).Adj)

@[simp]
theorem shape_adj {R : SimpleGraph Letter} {H : SimpleGraph (Fin n)} {v : Fin n → Letter}
    {i k : Fin n} : (shape R H v).Adj i k ↔ H.Adj i k ∧ R.Adj (v i) (v k) :=
  Iff.rfl

/-- **Combinatory sequence-to-shape map.** For a symmetric irreflexive relation $\mathcal R$ on
the alphabet and a base graph $H$ on the positions, the combinatory map $\vartheta_H$ sends each
sequence $v$ of the generalized $n$-cube to its shape $H_{\mathcal R}(v)$, as a map onto the set
$\{H_{\mathcal R}(v)\}$ of shapes.

Jin, Qin and Reidys define combinatory maps for pairing relations $\mathcal R$.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2. -/
def combinatoryMap (R : SimpleGraph Letter) (H : SimpleGraph (Fin n)) :
    (Fin n → Letter) → Set.range (shape R H) :=
  Set.rangeFactorization (shape R H)

/-- **The base pairing rule $\mathcal R^\dagger$ of combinatory maps.** The relation
$\mathcal R^\dagger$ on the alphabet is the path $\mathbf A - \mathbf B - \mathbf D - \mathbf C$:
it relates exactly the pairs $\{\mathbf A, \mathbf B\}$, $\{\mathbf B, \mathbf D\}$ and
$\{\mathbf D, \mathbf C\}$, in either order.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2. -/
def pairingDagger : SimpleGraph Letter where
  Adj x y := match x, y with
    | .A, .B | .B, .A | .B, .D | .D, .B | .D, .C | .C, .D => True
    | _, _ => False
  symm := ⟨fun x y h => by cases x <;> cases y <;> simp_all⟩
  loopless := ⟨fun x h => by cases x <;> simp_all⟩

instance : DecidableRel pairingDagger.Adj := fun x y => by
  cases x <;> cases y <;> simp only [pairingDagger] <;> infer_instance

/-- **Cycle base graph of combinatory maps.** Let $m = 2 \lfloor n/2 \rfloor$, which is $n$ for
even $n$ and $n - 1$ for odd $n$, and let $\sigma$ be an injection of $\{0, \dots, m - 1\}$ into
the positions. The base graph $\mathcal H = C_m(\sigma)$ is the graph on the positions with the
edges $\{\sigma(i), \sigma(i + 1)\}$, the index $i + 1$ read modulo $m$. For even $n$, $\sigma$ is
a permutation $\sigma_n$ of the positions and $\mathcal H = C_n(\sigma_n)$; for odd $n$, $\sigma$
is a bijection $\sigma_{n-1}$ onto the positions other than one position $u$, and
$\mathcal H = C_{n-1}(\sigma_{n-1}) \cup \{u\}$ leaves $u$ isolated. The edge formula gives a single
edge for $m = 2$ and no edge for $m = 0$.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2, equation (2.5). -/
def cycleBaseGraph (σ : Fin (2 * (n / 2)) ↪ Fin n) : SimpleGraph (Fin n) :=
  (cycleGraph (2 * (n / 2))).map σ

instance (σ : Fin (2 * (n / 2)) ↪ Fin n) : DecidableRel (cycleBaseGraph σ).Adj :=
  inferInstanceAs (DecidableRel ((cycleGraph (2 * (n / 2))).map σ).Adj)

/-! ### Pairing relations are the bipartite relations -/

-- The simple graph on the alphabet with the six possible edges switched on by six Booleans.
private def edgeTable (b₁ b₂ b₃ b₄ b₅ b₆ : Bool) : Letter → Letter → Bool
  | .A, .A => false | .A, .B => b₁ | .A, .C => b₂ | .A, .D => b₃
  | .B, .A => b₁ | .B, .B => false | .B, .C => b₄ | .B, .D => b₅
  | .C, .A => b₂ | .C, .B => b₄ | .C, .C => false | .C, .D => b₆
  | .D, .A => b₃ | .D, .B => b₅ | .D, .C => b₆ | .D, .D => false

-- Each of the 64 graphs on the alphabet with no triangle has a two-colouring.
private theorem edgeTable_twoColoring : ∀ b₁ b₂ b₃ b₄ b₅ b₆ : Bool,
    (∀ x y z : Letter, x ≠ z → edgeTable b₁ b₂ b₃ b₄ b₅ b₆ x y = true →
      edgeTable b₁ b₂ b₃ b₄ b₅ b₆ y z = true → edgeTable b₁ b₂ b₃ b₄ b₅ b₆ x z = false) →
    ∃ c : Letter → Bool, ∀ x y, edgeTable b₁ b₂ b₃ b₄ b₅ b₆ x y = true → c x ≠ c y := by
  decide

/-- **Pairing relations of combinatory maps are the bipartite relations.** A symmetric irreflexive
relation $\mathcal R$ on the four-letter alphabet $\mathcal A$, viewed as a simple graph, is a
pairing relation ($(x, y), (y, z) \in \mathcal R$ and $x \ne z$ imply $(x, z) \notin \mathcal R$)
if and only if it is a bipartite graph.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2 (after conditions (2.1)–(2.3)). -/
theorem isPairingRelation_iff_isBipartite (R : SimpleGraph Letter) :
    IsPairingRelation R ↔ R.IsBipartite := by
  classical
  constructor
  · intro hR
    have hR' : ∀ x y, R.Adj x y ↔ edgeTable (decide (R.Adj .A .B)) (decide (R.Adj .A .C))
        (decide (R.Adj .A .D)) (decide (R.Adj .B .C)) (decide (R.Adj .B .D))
        (decide (R.Adj .C .D)) x y = true := by
      intro x y
      cases x <;> cases y <;>
        simp only [edgeTable, decide_eq_true_eq, Bool.false_eq_true, SimpleGraph.irrefl,
          R.adj_comm .B .A, R.adj_comm .C .A, R.adj_comm .D .A, R.adj_comm .C .B,
          R.adj_comm .D .B, R.adj_comm .D .C]
    obtain ⟨c, hc⟩ := edgeTable_twoColoring _ _ _ _ _ _ fun x y z hxz hxy hyz => by
      have := hR hxz ((hR' x y).2 hxy) ((hR' y z).2 hyz)
      rw [hR'] at this
      simpa using this
    refine ⟨Coloring.mk (fun x => if c x then (0 : Fin 2) else 1) fun {x y} h => ?_⟩
    have hxy := hc x y ((hR' x y).1 h)
    revert hxy
    generalize c x = a
    generalize c y = b
    cases a <;> cases b <;> decide
  · rintro ⟨C⟩ x y z hxz hxy hyz hxz'
    have key : ∀ a b c : Fin 2, a ≠ b → b ≠ c → a ≠ c → False := by decide
    exact key _ _ _ (C.valid hxy) (C.valid hyz) (C.valid hxz')

-- `R†` is a pairing relation.
theorem isPairingRelation_pairingDagger : IsPairingRelation pairingDagger := by
  intro x y z
  revert x y z
  decide

/-! ### Shapes -/

/-- **Shapes of combinatory maps are saturated.** For every symmetric irreflexive relation
$\mathcal R$ on the alphabet, base graph $H$ and sequence $v$, the shape $H_{\mathcal R}(v)$ is
the largest subgraph $S$ of $H$ compatible with $\mathcal R$, that is, with
$(v_i, v_k) \in \mathcal R$ for every edge $\{i, k\}$ of $S$.

Jin, Qin and Reidys note this maximality for their pairing relations, there written with
$\mathcal R^\dagger$.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 2 (after equation (2.4)). -/
theorem shape_isGreatest (R : SimpleGraph Letter) (H : SimpleGraph (Fin n))
    (v : Fin n → Letter) :
    IsGreatest {S : SimpleGraph (Fin n) | S ≤ H ∧ ∀ ⦃i k⦄, S.Adj i k → R.Adj (v i) (v k)}
      (shape R H v) :=
  ⟨⟨inf_le_left, fun _ _ h => h.2⟩, fun _ hS _ _ h => ⟨hS.1 h, hS.2 h⟩⟩

/-- **Shapes of combinatory maps are bipartite.** For every pairing relation $\mathcal R$, every
base graph $H$ on the positions and every sequence $v$, the shape $H_{\mathcal R}(v)$ is a
bipartite graph.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 3, Lemma 1 (a). -/
theorem isBipartite_shape {R : SimpleGraph Letter} (hR : IsPairingRelation R)
    (H : SimpleGraph (Fin n)) (v : Fin n → Letter) : (shape R H v).IsBipartite :=
  (Colorable.of_hom (Hom.comap v R) ((isPairingRelation_iff_isBipartite R).1 hR)).mono_left
    inf_le_right

-- The letters `D` and `C` used to colour the two sides of a bipartite graph.
private def sideLetter : Fin 2 → Letter := ![.D, .C]

private theorem sideLetter_adj : ∀ a b : Fin 2, a ≠ b → pairingDagger.Adj (sideLetter a)
    (sideLetter b) := by
  decide

private theorem not_adj_A : ∀ x : Letter, x ≠ .B → ¬pairingDagger.Adj .A x := by
  decide

private theorem sideLetter_ne_B : ∀ a : Fin 2, sideLetter a ≠ .B := by
  decide

/-- **Induced bipartite subgraphs are shapes of the combinatory map of $\mathcal R^\dagger$.** Let
$H$ be a base graph on the positions and $M$ a set of positions such that the subgraph $H[M]$ of
$H$ induced by $M$ is bipartite. Then the graph on all the positions whose edges are the edges of
$H$ with both ends in $M$ is a shape of the combinatory map of the pairing relation
$\mathcal R^\dagger$: some sequence $v$ has exactly these edges in its shape
$H_{\mathcal R^\dagger}(v)$.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 3, Lemma 1 (b), with induced subgraphs as defined there: those
with edge set $\{\{i, j\} \in E_H \mid i, j \in M\}$ for a set $M$ of positions. -/
theorem exists_shape_adj_iff_of_isBipartite_induce (H : SimpleGraph (Fin n)) (M : Set (Fin n))
    (hM : (H.induce M).IsBipartite) :
    ∃ v : Fin n → Letter, ∀ i k,
      (shape pairingDagger H v).Adj i k ↔ H.Adj i k ∧ i ∈ M ∧ k ∈ M := by
  classical
  obtain ⟨C⟩ := hM
  set v : Fin n → Letter := fun i => if h : i ∈ M then sideLetter (C ⟨i, h⟩) else .A with hv
  refine ⟨v, fun i k => ?_⟩
  rw [shape_adj]
  constructor
  · rintro ⟨hik, hR⟩
    refine ⟨hik, ?_, ?_⟩
    · by_contra hi
      have hvi : v i = .A := by simp [hv, hi]
      rw [hvi] at hR
      refine not_adj_A (v k) ?_ hR
      by_cases hk : k ∈ M
      · simp only [hv, dite_eq_left hk]
        exact sideLetter_ne_B _
      · simp [hv, hk]
    · by_contra hk
      have hvk : v k = .A := by simp [hv, hk]
      rw [hvk] at hR
      refine not_adj_A (v i) ?_ hR.symm
      by_cases hi : i ∈ M
      · simp only [hv, dite_eq_left hi]
        exact sideLetter_ne_B _
      · simp [hv, hi]
  · rintro ⟨hik, hi, hk⟩
    refine ⟨hik, ?_⟩
    have hc : C ⟨i, hi⟩ ≠ C ⟨k, hk⟩ := C.valid (by simpa using hik)
    simp only [hv, dite_eq_left hi, dite_eq_left hk]
    exact sideLetter_adj _ _ hc

/-! ### Every subgraph of the cycle base graph is a shape -/

-- The shape of a sequence for the image of a graph under an injection is the image of the
-- shape of the restricted sequence.
theorem shape_map (R : SimpleGraph Letter) {m : ℕ} (σ : Fin m ↪ Fin n)
    (G : SimpleGraph (Fin m)) (v : Fin n → Letter) :
    shape R (G.map σ) v = (shape R G (v ∘ σ)).map σ := by
  ext i k
  simp only [shape_adj, map_adj, Function.comp_apply]
  constructor
  · rintro ⟨⟨p, q, hpq, rfl, rfl⟩, h⟩
    exact ⟨p, q, ⟨hpq, h⟩, rfl, rfl⟩
  · rintro ⟨p, q, ⟨hpq, h⟩, rfl, rfl⟩
    exact ⟨⟨p, q, hpq, rfl, rfl⟩, h⟩

-- The next letter of the walk that realizes a subgraph of a cycle: from `x`, a letter related to
-- `x` for an edge (`true`) and one unrelated to `x` for a non-edge (`false`).
private def step : Letter → Bool → Letter
  | .A, true => .B
  | .A, false => .D
  | .B, true => .D
  | .B, false => .C
  | .C, true => .D
  | .C, false => .C
  | .D, true => .C
  | .D, false => .D

private theorem adj_step :
    ∀ (x : Letter) (b : Bool), pairingDagger.Adj x (step x b) ↔ b = true := by
  decide

private theorem not_adj_step_step_A :
    ∀ (x : Letter) (b b' : Bool), ¬pairingDagger.Adj (step (step x b) b') .A := by
  decide

-- The walk that starts at `A` and reads the edges `s 0, s 1, …`.
private def walk (s : ℕ → Bool) : ℕ → Letter
  | 0 => .A
  | t + 1 => step (walk s t) (s t)

-- On a cycle of even length `j + 2`, every subgraph is a shape.
private theorem exists_shape_cycleGraph_eq (j : ℕ) (hm : Even (j + 2))
    (S : SimpleGraph (Fin (j + 2))) (hS : S ≤ cycleGraph (j + 2)) :
    ∃ w : Fin (j + 2) → Letter, shape pairingDagger (cycleGraph (j + 2)) w = S := by
  classical
  by_cases hfull : S = cycleGraph (j + 2)
  · -- the whole cycle: alternate `A` and `B`
    subst hfull
    let c := cycleGraph.bicoloring_of_even (j + 2) hm
    refine ⟨fun x => if c x then .A else .B, ?_⟩
    ext x y
    simp only [shape_adj, and_iff_left_iff_imp]
    intro hxy
    have hc := c.valid hxy
    revert hc
    generalize c x = a
    generalize c y = b
    cases a <;> cases b <;> decide
  -- an edge `{p, p + 1}` of the cycle that `S` lacks
  obtain ⟨p, hp⟩ : ∃ p : Fin (j + 2), ¬S.Adj p (p + 1) := by
    by_contra! h
    refine hfull (le_antisymm hS fun x y hxy => ?_)
    rcases cycleGraph_adj.1 hxy with hxy' | hxy'
    · obtain rfl : x = y + 1 := by rw [← hxy']; abel
      exact (h y).symm
    · obtain rfl : y = x + 1 := by rw [← hxy']; abel
      exact h x
  -- read the edges from the position `a = p + 1` on
  set a := p + 1 with ha
  let s : ℕ → Bool := fun t =>
    decide (S.Adj (a + Fin.ofNat (j + 2) t) (a + Fin.ofNat (j + 2) t + 1))
  set w : Fin (j + 2) → Letter := fun x => walk s (x - a).val with hw
  have hwrap : ∀ x : Fin (j + 2), x - a = Fin.last (j + 1) ↔ x = p := by
    intro x
    rw [sub_eq_iff_eq_add]
    have : Fin.last (j + 1) + a = p := by
      rw [ha, add_comm p 1, ← add_assoc, Fin.last_add_one, zero_add]
    rw [this]
  have key : ∀ x : Fin (j + 2), pairingDagger.Adj (w x) (w (x + 1)) ↔ S.Adj x (x + 1) := by
    intro x
    by_cases hx : x = p
    · -- the missing edge: `w (p + 1) = A` and `w p` is unrelated to `A`
      have h1 : w (x + 1) = .A := by simp [hw, hx, ha, walk]
      have h2 : w x = walk s (j + 1) := by simp [hw, (hwrap x).2 hx]
      rw [h1, h2]
      refine iff_of_false ?_ (by rw [hx, ← ha]; exact hp)
      rcases j with _ | j
      · have hs : s 0 = false := by
          have h11 : a + 1 = p := by
            have := p.isLt
            rw [ha]
            ext
            simp only [Fin.val_add, Fin.val_one]
            omega
          simp only [s, Fin.ofNat_zero, add_zero, h11, decide_eq_false_iff_not]
          exact fun h => hp h.symm
        simp only [walk, hs, step]
        decide
      · exact not_adj_step_step_A _ _ _
    · have hne : x - a ≠ Fin.last (j + 1) := fun h => hx ((hwrap x).1 h)
      have hval : (x + 1 - a).val = (x - a).val + 1 := by
        rw [show x + 1 - a = (x - a) + 1 by abel, Fin.val_add_one, ite_eq_right hne]
      have hcast : a + Fin.ofNat (j + 2) (x - a).val = x := by
        rw [Fin.ofNat_val_eq_self, add_sub_cancel]
      simp only [hw, hval, walk, adj_step, s, hcast, decide_eq_true_iff]
  refine ⟨w, ?_⟩
  ext x y
  simp only [shape_adj]
  constructor
  · rintro ⟨hxy, hR⟩
    rcases cycleGraph_adj.1 hxy with hxy' | hxy'
    · obtain rfl : x = y + 1 := by rw [← hxy']; abel
      exact ((key y).1 hR.symm).symm
    · obtain rfl : y = x + 1 := by rw [← hxy']; abel
      exact (key x).1 hR
  · intro hxy
    refine ⟨hS hxy, ?_⟩
    rcases cycleGraph_adj.1 (hS hxy) with hxy' | hxy'
    · obtain rfl : x = y + 1 := by rw [← hxy']; abel
      exact ((key y).2 hxy.symm).symm
    · obtain rfl : y = x + 1 := by rw [← hxy']; abel
      exact (key x).2 hxy

-- Every subgraph of the image of an even cycle under an injection is a shape.
private theorem exists_shape_map_cycleGraph_eq {m : ℕ} (hm : Even m) (σ : Fin m ↪ Fin n)
    {S : SimpleGraph (Fin n)} (hS : S ≤ (cycleGraph m).map σ) :
    ∃ v : Fin n → Letter, shape pairingDagger ((cycleGraph m).map σ) v = S := by
  classical
  have hS' : S.comap σ ≤ cycleGraph m := fun p q h => map_adj_apply.1 (hS h)
  obtain ⟨w, hw⟩ : ∃ w : Fin m → Letter, shape pairingDagger (cycleGraph m) w = S.comap σ := by
    rcases m with _ | _ | j
    · exact ⟨Fin.elim0, Subsingleton.elim _ _⟩
    · exact absurd hm (by decide)
    · exact exists_shape_cycleGraph_eq j hm _ hS'
  refine ⟨Function.extend σ w fun _ => .A, ?_⟩
  rw [shape_map, Function.extend_comp σ.injective, hw, map_comap_eq_inf]
  exact inf_eq_left.2 (hS.trans (map_monotone σ le_top))

/-- **Subgraphs of the cycle base graph are shapes of the combinatory map of $\mathcal R^\dagger$.**
Let $m = 2 \lfloor n/2 \rfloor$ and let $\mathcal H = C_m(\sigma)$ be the cycle base graph of an
injection $\sigma$ of $\{0, \dots, m - 1\}$ into the positions. Every subgraph $S$ of
$\mathcal H$ is a shape of the combinatory map $\vartheta_{\mathcal H}$ of the pairing relation
$\mathcal R^\dagger$: some sequence $v$ has $\mathcal H_{\mathcal R^\dagger}(v) = S$.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 3, Lemma 1 (c). -/
theorem exists_shape_eq_of_le_cycleBaseGraph (σ : Fin (2 * (n / 2)) ↪ Fin n)
    {S : SimpleGraph (Fin n)} (hS : S ≤ cycleBaseGraph σ) :
    ∃ v : Fin n → Letter, shape pairingDagger (cycleBaseGraph σ) v = S :=
  exists_shape_map_cycleGraph_eq (even_two_mul _) σ hS

/-! ### Many shapes with large preimages -/

-- The sequences that the combinatory map sends to a shape `S` are those of shape `S`.
theorem preimage_combinatoryMap (R : SimpleGraph Letter) (H : SimpleGraph (Fin n))
    (S : Set.range (shape R H)) :
    combinatoryMap R H ⁻¹' {S} = {v | shape R H v = S} := by
  ext v
  simp [combinatoryMap, Subtype.ext_iff, Set.rangeFactorization_coe]

-- The involution exchanging `A` with `B` and `C` with `D`.
private def swapLetter : Letter → Letter
  | .A => .B
  | .B => .A
  | .C => .D
  | .D => .C

private theorem swapLetter_swapLetter : ∀ x : Letter, swapLetter (swapLetter x) = x := by
  decide

private theorem not_adj_swapLetter :
    ∀ x y : Letter, pairingDagger.Adj x y → ¬pairingDagger.Adj (swapLetter x) y := by
  decide

section LargePreimages

variable {m : ℕ}

-- The positions `2h` and `2h + 1` of the cycle, for `h < m / 2`.
private def evenPos (h : Fin (m / 2)) : Fin m := ⟨2 * h, by omega⟩

private def oddPos (h : Fin (m / 2)) : Fin m := ⟨2 * h + 1, by omega⟩

-- The marked positions `σ (2h)`, `h ∈ M`.
private def marked (σ : Fin m ↪ Fin n) (M : Finset (Fin (m / 2))) : Finset (Fin n) :=
  M.image fun h => σ (evenPos h)

private theorem evenPos_mem_marked {σ : Fin m ↪ Fin n} {M : Finset (Fin (m / 2))}
    {h : Fin (m / 2)} : σ (evenPos h) ∈ marked σ M ↔ h ∈ M := by
  simp only [marked, Finset.mem_image]
  constructor
  · rintro ⟨h', hh', he⟩
    have he' := congrArg Fin.val (σ.injective he)
    simp only [evenPos] at he'
    have : h' = h := Fin.ext (by omega)
    exact this ▸ hh'
  · exact fun hh => ⟨h, hh, rfl⟩

private theorem oddPos_notMem_marked {σ : Fin m ↪ Fin n} {M : Finset (Fin (m / 2))}
    {h : Fin (m / 2)} : σ (oddPos h) ∉ marked σ M := by
  simp only [marked, Finset.mem_image, not_exists, not_and]
  intro h' _ he
  have he' := congrArg Fin.val (σ.injective he)
  simp only [evenPos, oddPos] at he'
  omega

-- A marked position has no marked neighbour in the base graph.
private theorem notMem_marked_of_adj (hm : Even m) {σ : Fin m ↪ Fin n}
    {M : Finset (Fin (m / 2))} {i k : Fin n} (hi : i ∈ marked σ M)
    (hik : ((cycleGraph m).map σ).Adj i k) : k ∉ marked σ M := by
  intro hk
  simp only [marked, Finset.mem_image] at hi hk
  obtain ⟨h, -, rfl⟩ := hi
  obtain ⟨h', -, rfl⟩ := hk
  have hc := (cycleGraph.bicoloring_of_even m hm).valid (map_adj_apply.1 hik)
  change ¬decide ((2 * (h : ℕ)) % 2 = 0) = decide ((2 * (h' : ℕ)) % 2 = 0) at hc
  simp at hc

-- The shape `S_M`: the base graph without the edges at the marked positions.
private def shapeOf (σ : Fin m ↪ Fin n) (M : Finset (Fin (m / 2))) : SimpleGraph (Fin n) where
  Adj i k := ((cycleGraph m).map σ).Adj i k ∧ i ∉ marked σ M ∧ k ∉ marked σ M
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

-- Swap the letters at the marked positions.
private def swapAt (σ : Fin m ↪ Fin n) (M : Finset (Fin (m / 2))) (v : Fin n → Letter) :
    Fin n → Letter :=
  fun i => if i ∈ marked σ M then swapLetter (v i) else v i

private theorem swapAt_swapAt (σ : Fin m ↪ Fin n) (M : Finset (Fin (m / 2)))
    (v : Fin n → Letter) : swapAt σ M (swapAt σ M v) = v := by
  funext i
  by_cases hi : i ∈ marked σ M <;> simp [swapAt, hi, swapLetter_swapLetter]

private theorem shape_swapAt (hm : Even m) (σ : Fin m ↪ Fin n) (M : Finset (Fin (m / 2)))
    {v : Fin n → Letter}
    (hv : shape pairingDagger ((cycleGraph m).map σ) v = (cycleGraph m).map σ) :
    shape pairingDagger ((cycleGraph m).map σ) (swapAt σ M v) = shapeOf σ M := by
  have hR : ∀ {i k}, ((cycleGraph m).map σ).Adj i k → pairingDagger.Adj (v i) (v k) := by
    intro i k hik
    rw [← hv] at hik
    exact hik.2
  ext i k
  simp only [shape_adj]
  change _ ↔ _ ∧ _ ∧ _
  constructor
  · rintro ⟨hik, hsw⟩
    refine ⟨hik, fun hi => ?_, fun hk => ?_⟩
    · have hk := notMem_marked_of_adj hm hi hik
      simp only [swapAt, hi, hk, ite_true, ite_false] at hsw
      exact not_adj_swapLetter _ _ (hR hik) hsw
    · have hi := notMem_marked_of_adj hm hk hik.symm
      simp only [swapAt, hi, hk, ite_true, ite_false] at hsw
      exact not_adj_swapLetter _ _ (hR hik).symm hsw.symm
  · rintro ⟨hik, hi, hk⟩
    refine ⟨hik, ?_⟩
    simp only [swapAt, hi, hk, ite_false]
    exact hR hik

private theorem shapeOf_injective (σ : Fin m ↪ Fin n) : Function.Injective (shapeOf σ) := by
  intro M M' hMM'
  ext h
  have hadj : ((cycleGraph m).map σ).Adj (σ (evenPos h)) (σ (oddPos h)) := by
    rw [map_adj_apply, cycleGraph_adj']
    right
    rw [Fin.sub_val_of_le (by simp [Fin.le_iff_val_le_val, evenPos, oddPos])]
    simp [evenPos, oddPos]
  have key : ∀ M, (shapeOf σ M).Adj (σ (evenPos h)) (σ (oddPos h)) ↔ h ∉ M := fun M => by
    change _ ∧ _ ∧ _ ↔ _
    simp only [hadj, true_and, evenPos_mem_marked, oddPos_notMem_marked, not_false_eq_true,
      and_true]
  have h1 := key M
  rw [hMM', key M'] at h1
  tauto

private theorem ncard_preimage_le_shapeOf (hm : Even m) (σ : Fin m ↪ Fin n)
    (M : Finset (Fin (m / 2))) :
    {v : Fin n → Letter |
        shape pairingDagger ((cycleGraph m).map σ) v = (cycleGraph m).map σ}.ncard ≤
      {v : Fin n → Letter | shape pairingDagger ((cycleGraph m).map σ) v = shapeOf σ M}.ncard := by
  refine Set.ncard_le_ncard_of_injOn (swapAt σ M) (fun v hv => shape_swapAt hm σ M hv) ?_
  intro v _ w _ hvw
  rw [← swapAt_swapAt σ M v, hvw, swapAt_swapAt]

private theorem ncard_preimage_map_cycleGraph_ge (σ : Fin m ↪ Fin n) :
    (if m < n then 4 else 1) *
        {w : Fin m → Letter | shape pairingDagger (cycleGraph m) w = cycleGraph m}.ncard ≤
      {v : Fin n → Letter |
        shape pairingDagger ((cycleGraph m).map σ) v = (cycleGraph m).map σ}.ncard := by
  classical
  set T : Set Letter := if m < n then Set.univ else {.A} with hT
  have hTcard : T.ncard = if m < n then 4 else 1 := by
    by_cases hmn : m < n
    · simp [hT, hmn, Nat.card_eq_fintype_card, card_letter]
    · simp [hT, hmn]
  rw [← hTcard, mul_comm, ← Set.ncard_prod]
  refine Set.ncard_le_ncard_of_injOn (fun p => Function.extend σ p.1 fun _ => p.2) ?_ ?_
  · rintro ⟨w, a⟩ ⟨hw, -⟩
    simp only [Set.mem_ofPred_eq] at hw ⊢
    rw [shape_map, Function.extend_comp σ.injective, hw]
  · rintro ⟨w, a⟩ ⟨-, ha⟩ ⟨w', a'⟩ ⟨-, ha'⟩ h
    simp only at h
    have hw : w = w' := by
      have := congrArg (· ∘ σ) h
      simpa [Function.extend_comp σ.injective] using this
    subst hw
    by_cases hmn : m < n
    · obtain ⟨u, hu⟩ : ∃ u, u ∉ Set.range σ := by
        by_contra! hall
        have := Fintype.card_le_of_surjective σ fun u => hall u
        simp only [Fintype.card_fin] at this
        omega
      have hu' := congrFun h u
      rw [Function.extend_apply' _ _ _ hu, Function.extend_apply' _ _ _ hu] at hu'
      rw [hu']
    · simp only [hT, hmn, ite_false, Set.mem_singleton_iff] at ha ha'
      rw [ha, ha']

private theorem shape_cycleGraph_eq_iff (j : ℕ) (w : Fin (j + 2) → Letter) :
    shape pairingDagger (cycleGraph (j + 2)) w = cycleGraph (j + 2) ↔
      ∀ p : Fin (j + 2), pairingDagger.Adj (w p) (w (p + 1)) := by
  constructor
  · intro h p
    have hadj : (cycleGraph (j + 2)).Adj p (p + 1) := cycleGraph_adj.2 (Or.inr (by abel))
    rw [← h] at hadj
    exact hadj.2
  · intro h
    ext x y
    simp only [shape_adj, and_iff_left_iff_imp]
    intro hxy
    rcases cycleGraph_adj.1 hxy with hxy' | hxy'
    · obtain rfl : x = y + 1 := by rw [← hxy']; abel
      exact (h y).symm
    · obtain rfl : y = x + 1 := by rw [← hxy']; abel
      exact h x

-- The zero-one matrix of `R†`.
private def daggerMatrix : Matrix Letter Letter ℕ :=
  Matrix.of fun a b => if pairingDagger.Adj a b then 1 else 0

private theorem daggerMatrix_pow_four : daggerMatrix ^ 4 + 1 = 3 • daggerMatrix ^ 2 := by
  decide

private theorem trace_daggerMatrix_pow_two : (daggerMatrix ^ 2).trace = 6 := by
  decide

private theorem trace_daggerMatrix_pow_zero : (daggerMatrix ^ 0).trace = 4 := by
  decide

private theorem ncard_full_cycle (hm : Even m) (hm0 : m ≠ 0) :
    {w : Fin m → Letter | shape pairingDagger (cycleGraph m) w = cycleGraph m}.ncard =
      (daggerMatrix ^ m).trace := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 2 := ⟨m - 2, by obtain ⟨r, rfl⟩ := hm; omega⟩
  rw [daggerMatrix, ← Matrix.card_cyclic_rel_eq_trace_pow, ← Set.ncard_coe_finset]
  congr 1
  ext w
  simp [shape_cycleGraph_eq_iff]

private theorem ncard_full_cycle_of_eq_zero (hm0 : m = 0) :
    {w : Fin m → Letter | shape pairingDagger (cycleGraph m) w = cycleGraph m}.ncard = 1 := by
  subst hm0
  have : {w : Fin 0 → Letter | shape pairingDagger (cycleGraph 0) w = cycleGraph 0} =
      Set.univ :=
    Set.eq_univ_of_forall fun _ => Subsingleton.elim _ _
  rw [this, Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun]
  simp

private theorem trace_daggerMatrix_rec (k : ℕ) :
    (daggerMatrix ^ (2 * (k + 2))).trace + (daggerMatrix ^ (2 * k)).trace =
      3 * (daggerMatrix ^ (2 * (k + 1))).trace := by
  rw [show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add,
    pow_add]
  have h : daggerMatrix ^ (2 * k) * daggerMatrix ^ 4 + daggerMatrix ^ (2 * k) =
      3 • (daggerMatrix ^ (2 * k) * daggerMatrix ^ 2) := by
    calc daggerMatrix ^ (2 * k) * daggerMatrix ^ 4 + daggerMatrix ^ (2 * k)
        = daggerMatrix ^ (2 * k) * (daggerMatrix ^ 4 + 1) := by rw [mul_add, mul_one]
      _ = daggerMatrix ^ (2 * k) * (3 • daggerMatrix ^ 2) := by rw [daggerMatrix_pow_four]
      _ = 3 • (daggerMatrix ^ (2 * k) * daggerMatrix ^ 2) := by rw [mul_smul_comm]
  rw [← Matrix.trace_add, h, Matrix.trace_smul, smul_eq_mul]

open Real in
private theorem goldenRatio_pow_four : goldenRatio ^ 4 + 1 = 3 * goldenRatio ^ 2 := by
  linear_combination (goldenRatio ^ 2 + goldenRatio - 1) * goldenRatio_sq

open Real in
private theorem goldenConj_pow_four : goldenConj ^ 4 + 1 = 3 * goldenConj ^ 2 := by
  linear_combination (goldenConj ^ 2 + goldenConj - 1) * goldenConj_sq

open Real in
private theorem trace_daggerMatrix_pow (k : ℕ) :
    ((daggerMatrix ^ (2 * k)).trace : ℝ) = 2 * (goldenRatio ^ (2 * k) + goldenConj ^ (2 * k)) := by
  induction k using Nat.twoStepInduction with
  | zero => norm_num [Matrix.trace_one, card_letter]
  | one =>
    rw [trace_daggerMatrix_pow_two, mul_one, goldenRatio_sq, goldenConj_sq]
    push_cast
    linear_combination (-2 : ℝ) * goldenRatio_add_goldenConj
  | more k ih₀ ih₁ =>
    have hrec := trace_daggerMatrix_rec k
    have hrec' : ((daggerMatrix ^ (2 * (k + 2))).trace : ℝ) =
        3 * (daggerMatrix ^ (2 * (k + 1))).trace - (daggerMatrix ^ (2 * k)).trace := by
      have := congrArg (Nat.cast : ℕ → ℝ) hrec
      push_cast at this
      linarith
    have hφ : goldenRatio ^ (2 * (k + 2)) =
        3 * goldenRatio ^ (2 * (k + 1)) - goldenRatio ^ (2 * k) := by
      rw [show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add,
        pow_add]
      linear_combination goldenRatio ^ (2 * k) * goldenRatio_pow_four
    have hψ : goldenConj ^ (2 * (k + 2)) =
        3 * goldenConj ^ (2 * (k + 1)) - goldenConj ^ (2 * k) := by
      rw [show 2 * (k + 2) = 2 * k + 4 by ring, show 2 * (k + 1) = 2 * k + 2 by ring, pow_add,
        pow_add]
      linear_combination goldenConj ^ (2 * k) * goldenConj_pow_four
    rw [hrec', ih₀, ih₁, hφ, hψ]
    ring

open Real in
private theorem goldenRatio_goldenConj_odd_le (k : ℕ) :
    2 * (goldenRatio ^ (2 * k + 1) + goldenConj ^ (2 * k + 1)) ≤
      4 * (2 * (goldenRatio ^ (2 * k) + goldenConj ^ (2 * k))) := by
  have hφ : 0 ≤ goldenRatio ^ (2 * k) := pow_nonneg goldenRatio_pos.le _
  have hψ : 0 ≤ goldenConj ^ (2 * k) := (even_two_mul k).pow_nonneg _
  rw [pow_succ, pow_succ]
  nlinarith [goldenRatio_lt_two, goldenConj_neg]

end LargePreimages

open Real in
/-- **Many shapes of the combinatory map on the cycle base graph have large preimages.** Let
$n \ge 1$, let $\mu_\pm = (1 \pm \sqrt 5)/2$, let $m = 2 \lfloor n/2 \rfloor$ and let
$\mathcal H = C_m(\sigma)$ be the cycle base graph of an injection $\sigma$ of
$\{0, \dots, m - 1\}$ into the positions. For the combinatory map $\vartheta_{\mathcal H}$ of the
pairing relation $\mathcal R^\dagger$, the set of shapes $S$ with at least
$2(\mu_+^n + \mu_-^n)$ sequences in their preimage $\vartheta_{\mathcal H}^{-1}(S)$ has at least
$(\sqrt 2)^{n-1}$ elements.

Source: E. Y. Jin, J. Qin and C. M. Reidys, *Neutral networks of sequence to shape maps*,
arXiv:0706.0760 (2007), Section 3, Lemma 2, with $\mu_\pm$ as in (3.2). -/
theorem sqrt_two_pow_le_ncard_shapes_large_preimage (hn : 1 ≤ n)
    (σ : Fin (2 * (n / 2)) ↪ Fin n) :
    √2 ^ (n - 1) ≤ {S | 2 * (goldenRatio ^ n + goldenConj ^ n) ≤
      ((combinatoryMap pairingDagger (cycleBaseGraph σ)) ⁻¹' {S}).ncard}.ncard := by
  classical
  have hm : Even (2 * (n / 2)) := even_two_mul _
  -- every `S_M` has at least `2 (μ₊ⁿ + μ₋ⁿ)` sequences in its preimage
  have hpre : ∀ M : Finset (Fin (2 * (n / 2) / 2)), 2 * (goldenRatio ^ n + goldenConj ^ n) ≤
      ({v : Fin n → Letter |
        shape pairingDagger (cycleBaseGraph σ) v = shapeOf σ M}.ncard : ℝ) := by
    intro M
    refine le_trans ?_ (Nat.cast_le.2 ((ncard_preimage_map_cycleGraph_ge σ).trans
      (ncard_preimage_le_shapeOf hm σ M)))
    rcases Nat.even_or_odd n with hev | hodd
    · -- `n` even: the cycle runs through all `n` positions
      have hmn : 2 * (n / 2) = n := Nat.two_mul_div_two_of_even hev
      rw [ncard_full_cycle hm (by omega)]
      simp only [show ¬(2 * (n / 2) < n) by omega, ↓reduceIte, one_mul]
      rw [trace_daggerMatrix_pow (n / 2), hmn]
    · -- `n` odd: one position lies off the cycle
      have hmn : 2 * (n / 2) + 1 = n := Nat.two_mul_div_two_add_one_of_odd hodd
      simp only [show 2 * (n / 2) < n by omega, ↓reduceIte]
      by_cases hm0 : 2 * (n / 2) = 0
      · have hn1 : n = 1 := by omega
        rw [ncard_full_cycle_of_eq_zero hm0, hn1]
        norm_num [goldenRatio_add_goldenConj]
      · rw [ncard_full_cycle hm hm0]
        push_cast
        rw [trace_daggerMatrix_pow (n / 2)]
        have h := goldenRatio_goldenConj_odd_le (n / 2)
        rwa [hmn] at h
  -- the shapes `S_M` are distinct shapes
  have hshape : ∀ M : Finset (Fin (2 * (n / 2) / 2)),
      shapeOf σ M ∈ Set.range (shape pairingDagger (cycleBaseGraph σ)) := by
    intro M
    obtain ⟨v, hv⟩ := exists_shape_eq_of_le_cycleBaseGraph σ le_rfl
    exact ⟨swapAt σ M v, shape_swapAt hm σ M hv⟩
  set f : Finset (Fin (2 * (n / 2) / 2)) → Set.range (shape pairingDagger (cycleBaseGraph σ)) :=
    fun M => ⟨shapeOf σ M, hshape M⟩
  have hf : Function.Injective f := fun M M' h => shapeOf_injective σ (congrArg Subtype.val h)
  have hsub : Set.range f ⊆ {S | 2 * (goldenRatio ^ n + goldenConj ^ n) ≤
      ((combinatoryMap pairingDagger (cycleBaseGraph σ)) ⁻¹' {S}).ncard} := by
    rintro _ ⟨M, rfl⟩
    rw [Set.mem_ofPred_eq, preimage_combinatoryMap]
    exact hpre M
  have hcard : (Set.range f).ncard = 2 ^ (n / 2) := by
    rw [Set.ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_finset,
      Fintype.card_fin, Nat.mul_div_cancel_left _ two_pos]
  calc √2 ^ (n - 1) ≤ √2 ^ (2 * (n / 2)) :=
        pow_le_pow_right₀ Real.one_lt_sqrt_two.le (by omega)
    _ = 2 ^ (n / 2) := by rw [pow_mul, Real.sq_sqrt (by norm_num)]
    _ = ((Set.range f).ncard : ℝ) := by rw [hcard]; push_cast; ring
    _ ≤ _ := by exact_mod_cast Set.ncard_le_ncard hsub

end Domains.Biology.ComputationalBiology.CombinatoryMaps
