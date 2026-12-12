/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCover
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Combinatorics.Hall.Basic
import MathlibExt.Combinatorics.Hall.Fractional
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Fractional matching, isolated-vertex deficiency and the bipartite double cover

Store an undirected edge weight in both symmetric positions and zero off the graph.
Row sums are the loads at vertices, so the objective counts half the total load.
-/

namespace SimpleGraph.FractionalMatching

open Finset
open MathlibExt.Combinatorics.SimpleGraph.KonigMatchingCoverWanted (konig_matching_cover_general)
variable {V : Type*} [Fintype V] (G : SimpleGraph V)

/-- **Fractional matching.** Nonnegative symmetric weights vanish on nonedges, and the
incident weight at each vertex is at most one. The two oriented entries of an edge agree.

Source: Behrend, O and West, [*Sharp lower bounds on the fractional matching number*, §1, p. 1](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=1). -/
@[expose] public def Feasible (f : V → V → ℝ) : Prop :=
  (∀ i j, 0 ≤ f i j) ∧ (∀ i j, f i j = f j i) ∧ (∀ i j, ¬G.Adj i j → f i j = 0) ∧
    ∀ i, ∑ j, f i j ≤ 1

/-- **Size of a fractional matching.** Half the sum of the vertex loads counts each
undirected edge weight once. This formula also assigns zero to the empty graph.

Source: Behrend, O and West, [§1, p. 1](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=1). -/
@[expose] public noncomputable def value (f : V → V → ℝ) : ℝ := (∑ i, ∑ j, f i j) / 2

/-- **Fractional covering weights.** Vertex weights are nonnegative and each edge has
endpoint weights summing to at least one. This is the dual of the unweighted fractional
matching objective; the vertex weights are not required to be integral.

Source: Abu-Khzam et al., [§2.3, p. 3](https://www1.cs.columbia.edu/~rlc2119/papers/ACFLSS.pdf#page=3),
state the vertex-cover relaxation with nonnegative prices and unit edge demands. -/
@[expose] public def Cover (y : V → ℝ) : Prop := (∀ i, 0 ≤ y i) ∧ ∀ i j, G.Adj i j → 1 ≤ y i + y j

/-- **Fractional matching-cover weak duality.** Every feasible edge weighting has size
at most the total weight of any feasible fractional vertex cover.

Sources: Behrend, O and West, [§1, p. 1](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=1), give the edge capacities;
Abu-Khzam et al., [§2.3, p. 3](https://www1.cs.columbia.edu/~rlc2119/papers/ACFLSS.pdf#page=3), give the covering
constraints. Summing those inequalities gives weak duality. -/
public theorem weak_duality {f : V → V → ℝ} {y : V → ℝ} (hf : Feasible G f) (hy : Cover G y) :
    value f ≤ ∑ i, y i := by
  have row : (∑ i, ∑ j, y i * f i j) ≤ ∑ i, y i := by
    apply sum_le_sum; intro i _; rw [← mul_sum]
    simpa using mul_le_mul_of_nonneg_left (hf.2.2.2 i) (hy.1 i)
  have swap : (∑ i, ∑ j, y j * f i j) = ∑ i, ∑ j, y i * f i j := by
    rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hf.2.1 j i]
  have both : (∑ i, ∑ j, f i j) ≤ ∑ i, ∑ j, (y i + y j) * f i j := by
    apply sum_le_sum; intro i _; apply sum_le_sum; intro j _; by_cases edge : G.Adj i j
    · simpa using mul_le_mul_of_nonneg_right (hy.2 i j edge) (hf.1 i j)
    · simp [hf.2.2.1 i j edge]
  simp only [add_mul, sum_add_distrib, swap] at both; unfold value; linarith

private abbrev MSpace := G.bipartiteDoubleCover.Subgraph
private abbrev L (i : V) : V ⊕ V := .inl i
private abbrev R (i : V) : V ⊕ V := .inr i

-- An edge of a matching upstairs has a unique ordered representative: left first.
private noncomputable def crossEquiv (M : MSpace G) :
    {p : V × V // M.Adj (L p.1) (R p.2)} ≃ M.edgeSet := by
  let f (p : {p : V × V // M.Adj (L p.1) (R p.2)}) : M.edgeSet :=
    ⟨s(L p.val.1, R p.val.2), p.prop⟩
  apply Equiv.ofBijective f; constructor
  · intro a b eq; have e := Sym2.eq_iff.mp (congrArg Subtype.val eq)
    rcases e with ⟨x, y⟩ | ⟨bad, _⟩
    · exact Subtype.ext (Prod.ext (Sum.inl.inj x) (Sum.inr.inj y))
    · contradiction
  · rintro ⟨⟨x, y⟩, h⟩; have e := Subgraph.mem_edgeSet.mp h; cases x <;> cases y
    · exact (M.adj_sub e).elim
    · exact ⟨⟨(_, _), e⟩, rfl⟩
    · exact ⟨⟨(_, _), e.symm⟩, Subtype.ext Sym2.eq_swap⟩
    · exact (M.adj_sub e).elim

private noncomputable def bit (p : Prop) : ℝ := by classical exact if p then 1 else 0
private lemma bit_sum {A : Type*} [Fintype A] (p : A → Prop) [DecidablePred p] :
    (∑ a, bit (p a)) = (univ.filter p).card := by
  unfold bit; convert Finset.sum_boole (R := ℝ) p univ using 2; congr!
private lemma bit_nonneg (p : Prop) : 0 ≤ bit p := by classical by_cases h : p <;> simp [bit, h]
private lemma sparse {A : Type*} [Fintype A] (p : A → Prop) (one : ∀ a b, p a → p b → a = b) :
    ∑ a, bit (p a) ≤ 1 := by
  classical
  rw [bit_sum]
  exact_mod_cast (Finset.card_le_one_iff.mpr fun ha hb ↦
    one _ _ (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2)

private noncomputable def mark (M : MSpace G) (i j : V) := bit (M.Adj (L i) (R j))
-- Edge projection: Dahal–Suomela, §1.3 (1); see `half_integral_certificates`.
private noncomputable def symWeight (M : MSpace G) (i j : V) := (mark G M i j + mark G M j i) / 2
-- Vertex projection: Abu-Khzam et al., §2.4, Step 6; see `half_integral_certificates`.
private noncomputable def symPrice (C : Set (V ⊕ V)) (i : V) := (bit (L i ∈ C) + bit (R i ∈ C)) / 2

private lemma weight_ok (M : MSpace G) (hm : M.IsMatching) : Feasible G (symWeight G M) := by
  refine ⟨fun _ _ => div_nonneg (add_nonneg (bit_nonneg _) (bit_nonneg _)) (by norm_num),
    fun i j => by simp only [symWeight, add_comm], ?_, ?_⟩
  · intro i j off
    have a : ¬ M.Adj (L i) (R j) := fun e => off (M.adj_sub e)
    have b : ¬ M.Adj (L j) (R i) := fun e => off ((show G.Adj j i from M.adj_sub e).symm)
    simp [symWeight, mark, bit, a, b]
  · intro i; have a := sparse (fun j => M.Adj (L i) (R j))
      (fun _ _ e f => Sum.inr.inj (hm.eq_of_adj_left e f))
    have b := sparse (fun j => M.Adj (L j) (R i))
      (fun _ _ e f => Sum.inl.inj (hm.eq_of_adj_right e f))
    simp only [symWeight, ← sum_div, sum_add_distrib, mark]; linarith

omit [Fintype V] in
private lemma price_ok (C : Set (V ⊕ V)) (hc : G.bipartiteDoubleCover.IsVertexCover C) :
    Cover G (symPrice C) := by
  refine ⟨fun _ => div_nonneg (add_nonneg (bit_nonneg _) (bit_nonneg _)) (by norm_num), ?_⟩
  intro i j e
  have one (p q : Prop) (h : p ∨ q) : 1 ≤ bit p + bit q := by
    classical
    rcases h with h | h <;> by_cases hp : p <;> by_cases hq : q <;> simp_all [bit]
  have a := one _ _ (hc (show G.bipartiteDoubleCover.Adj (L i) (R j) from e))
  have b := one _ _ (hc (show G.bipartiteDoubleCover.Adj (L j) (R i) from e.symm))
  unfold symPrice; linarith

private lemma totals (M : MSpace G) (C : Set (V ⊕ V)) :
    2 * value (symWeight G M) = (M.edgeSet.ncard : ℝ) ∧ 2 * ∑ i, symPrice C i = (C.ncard : ℝ) := by
  classical
  have sumM : (∑ i, ∑ j, mark G M i j) = (M.edgeSet.ncard : ℝ) := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr (crossEquiv G M),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [← bit_sum, Fintype.sum_prod_type]; rfl
  have sw : (∑ i, ∑ j, mark G M j i) = ∑ i, ∑ j, mark G M i j := sum_comm
  constructor
  · unfold value symWeight; simp only [← sum_div, sum_add_distrib, sw, sumM]; ring
  · have sumC : (∑ v : V ⊕ V, bit (v ∈ C)) = (C.ncard : ℝ) := by
      rw [bit_sum, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Fintype.sum_sum_type] at sumC; unfold symPrice; rw [← sum_div, sum_add_distrib]; linarith

/-- **Fractional matching number.** The supremum of the sizes of all real fractional
matchings. For a finite graph it is attained, including in the empty and edgeless cases.
The relaxation here has only degree and nonnegativity constraints, not odd-set constraints.

Source: Behrend, O and West, [§1, p. 1](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=1). -/
public noncomputable def number : ℝ := sSup {z | ∃ f, Feasible G f ∧ z = value f}

private lemma half_step (p q : Prop) : (bit p + bit q) / 2 = 0 ∨ (bit p + bit q) / 2 = 1 / 2 ∨
    (bit p + bit q) / 2 = 1 := by
  classical by_cases hp : p <;> by_cases hq : q <;> norm_num [bit, hp, hq]

private lemma opt {f : V → V → ℝ} {y : V → ℝ} (hf : Feasible G f) (hy : Cover G y)
    (eq : value f = ∑ i, y i) :
    number G = value f := by
  apply IsGreatest.csSup_eq; refine ⟨⟨f, hf, rfl⟩, ?_⟩
  rintro z ⟨g, hg, rfl⟩; exact eq ▸ weak_duality G hg hy

/-- **Simultaneous half-integral primal and dual optima.** There exist a fractional
matching and a fractional vertex cover of the same optimal weight, each using only
$0, 1 / 2, 1$. Twice the optimum is at once the size of a matching and the size of a vertex
cover in the bipartite double cover of the graph.

Sources:
- Scheinerman and Ullman, *Fractional Graph Theory*, Theorem 2.1.5, as stated by
  [Choi, Kim and O, Theorem 4, p. 3](https://arxiv.org/pdf/1512.07595v1#page=3), give a half-integral optimal matching.
- Dahal and Suomela, [§1.3, (1), p. 3](https://arxiv.org/pdf/2303.05250#page=3), average the two
  copies of each edge of a double-cover matching.
- Abu-Khzam et al., [§2.4, Steps 1–6 and Theorems 3–4, pp. 4–6](https://www1.cs.columbia.edu/~rlc2119/papers/ACFLSS.pdf#page=4),
  obtain a half-integral vertex weighting by averaging the two copies of each vertex in a
  minimum cover of the double cover.
- [Balinski (1965)](https://doi.org/10.1287/mnsc.12.3.253) proved half-integrality of the degree-constrained
  matching polyhedron, as recorded by [Király and Pap, p. 7](https://egres.elte.hu/tr/egres-08-13.pdf#page=8).
  The two projected weights are optimal here because their totals agree and weak duality holds. -/
public theorem half_integral_certificates : ∃ (f : V → V → ℝ) (y : V → ℝ),
    Feasible G f ∧ Cover G y ∧ number G = value f ∧ number G = ∑ i, y i ∧
    (∀ i j, f i j = 0 ∨ f i j = 1 / 2 ∨ f i j = 1) ∧ (∀ i, y i = 0 ∨ y i = 1 / 2 ∨ y i = 1) ∧
    ∃ (M : G.bipartiteDoubleCover.Subgraph) (C : Set (V ⊕ V)), M.IsMatching ∧
      G.bipartiteDoubleCover.IsVertexCover C ∧ M.edgeSet.ncard = C.ncard ∧
      2 * number G = C.ncard := by
  classical
  obtain ⟨M, C, hm, hc, tight⟩ :=
    konig_matching_cover_general G.bipartiteDoubleCover G.isBipartite_bipartiteDoubleCover
  obtain ⟨a, b⟩ := totals G M C; rw [tight] at a
  have eq : value (symWeight G M) = ∑ i, symPrice C i := by linarith
  have hf := weight_ok G M hm; have hy := price_ok G C hc
  have nu := opt G hf hy eq
  exact ⟨_, _, hf, hy, nu, nu.trans eq, fun _ _ => half_step _ _,
    fun _ => half_step _ _, M, C, hm, hc, tight, nu ▸ a⟩

/-- **Optimal values bound every feasible matching and cover.** Either side can certify
the optimum: no matching weight exceeds the fractional matching number, and no feasible
cover costs less. The unrestricted real relaxation and the half-integral optima agree.

Source: Behrend, O and West, [§1, pp. 1–2](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=1),
for the fractional matching number; the cover bound is the dual certificate form. -/
public theorem bounds : (∀ f, Feasible G f → value f ≤ number G) ∧
    ∀ y, Cover G y → number G ≤ ∑ i, y i := by
  obtain ⟨f, y, hf, hy, a, b, _⟩ := half_integral_certificates G
  exact ⟨fun g hg => b ▸ weak_duality G hg hy, fun z hz => a ▸ weak_duality G hf hz⟩

/-- **Isolated vertices after deletion.** Among the vertices outside $S$, take precisely
those all of whose neighbors were deleted. Original isolates are retained unless deleted.

Source: Behrend, O and West, [§1, fractional Berge–Tutte formula, p. 3](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=3). -/
@[expose] public def isolates [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : Finset V :=
  univ.filter (fun i => i ∉ S ∧ ∀ j, G.Adj i j → j ∈ S)

/-- **Signed isolated-vertex deficiency.** For a deletion set $S$ this is the number of
isolated vertices left in $G-S$ minus $|S|$, in the integers. It can be negative.

Source: Behrend, O and West, [§1, p. 3](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=3), use the signed
isolate deficiency and state the same formula. -/
@[expose] public def deficiency [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) : ℤ :=
  ((isolates G S).card : ℤ) - S.card

private noncomputable def price (S Z : Finset V) (i : V) := (1 + bit (i ∈ S) - bit (i ∈ Z)) / 2
private lemma price_sum (S Z : Finset V) : 2 * (∑ i, price S Z i) =
    (Fintype.card V : ℝ) + S.card - Z.card := by
  classical
  unfold price; rw [← sum_div, sum_sub_distrib, sum_add_distrib, bit_sum, bit_sum]; simp; ring

private lemma price_valid [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    Cover G (price S (isolates G S)) := by
  classical
  have val (i : V) : price S (isolates G S) i =
      if i ∈ S then 1 else if i ∈ isolates G S then 0 else 1 / 2 := by
    have off : i ∈ isolates G S → i ∉ S := fun h => (mem_filter.mp h).2.1
    by_cases h : i ∈ S <;> by_cases z : i ∈ isolates G S <;> simp_all [price, bit]
  constructor
  · intro i; rw [val]; split_ifs <;> norm_num
  · intro i j adj
    have l (hi : i ∈ isolates G S) : j ∈ S := (mem_filter.mp hi).2.2 j adj
    have r (hj : j ∈ isolates G S) : i ∈ S := (mem_filter.mp hj).2.2 i adj.symm
    rw [val, val]; split_ifs <;> simp_all; norm_num

private lemma deletion_bound [DecidableEq V] [DecidableRel G.Adj] (S : Finset V) :
    (deficiency G S : ℝ) ≤ Fintype.card V - 2 * number G := by
  have h := (bounds G).2 _ (price_valid G S); have eq := price_sum S (isolates G S)
  push_cast [deficiency]; linarith

/-- **Fractional Berge–Tutte formula, with an attaining deletion set.** The maximum over
all $S$ of $i(G-S)-|S|$ is $|V|-2\nu_f(G)$, where $i$ counts isolated vertices and
$\nu_f$ is the real fractional matching number. No connectedness or absence of isolates
is required. Unlike the ordinary Berge–Tutte formula, odd components are not counted.

Sources:
- Scheinerman and Ullman, *Fractional Graph Theory*, Theorem 2.2.6, as stated by
  [Choi, Kim and O, Theorem 2, p. 3](https://arxiv.org/pdf/1512.07595v1#page=3), give the formula.
- Behrend, O and West, [§1, p. 3](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=3), use the signed
  isolate deficiency and state the same formula. -/
public theorem fractional_berge_tutte [DecidableEq V] [DecidableRel G.Adj] :
    ∃ S : Finset V, (∀ T, deficiency G T ≤ deficiency G S) ∧
      2 * number G = Fintype.card V - (deficiency G S : ℝ) := by
  classical
  obtain ⟨_, y, _, hy, _, optY, _, half, _⟩ := half_integral_certificates G
  let S := univ.filter (fun i => y i = 1); let Z := univ.filter (fun i => y i = 0)
  have same : price S Z = y := by
    funext i; rcases half i with a | a | a <;> norm_num [price, bit, S, Z, a]
  have sub : Z ⊆ isolates G S := by
    intro i hi; have z := (mem_filter.mp hi).2; refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · simp [S, z]
    · intro j adj; have bound := hy.2 i j adj
      rcases half j with v | v | v <;> simp_all [S] <;> linarith
  have le : (Z.card : ℝ) ≤ (isolates G S).card := by exact_mod_cast card_le_card sub
  have eq := price_sum S Z; rw [same, ← optY] at eq
  have upper := deletion_bound G S
  have tight : (deficiency G S : ℝ) = Fintype.card V - 2 * number G := by
    push_cast [deficiency] at *; linarith
  refine ⟨S, fun T => ?_, by linarith⟩
  exact_mod_cast (deletion_bound G T).trans tight.ge

/-- **Fractional perfect matching criterion.** There is a feasible edge weighting that
saturates every vertex exactly when deleting any $S$ leaves at most $|S|$ isolated
vertices. The empty vertex type satisfies both sides.

Source: Behrend, O and West, [§1, p. 3](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=3), state the isolate
criterion and attribute it implicitly to Pulleyblank, [*Minimum node covers and 2-bicritical
graphs* (1979)](https://doi.org/10.1007/BF01588228). -/
public theorem perfect_iff_deletions [DecidableEq V] [DecidableRel G.Adj] :
    (∃ f : V → V → ℝ, Feasible G f ∧ ∀ i, ∑ j, f i j = 1) ↔
    ∀ S : Finset V, (isolates G S).card ≤ S.card := by
  classical
  obtain ⟨S, _, tight⟩ := fractional_berge_tutte G
  constructor
  · rintro ⟨f, hf, all⟩ T; have opt := (bounds G).1 f hf
    simp only [value, all, sum_const, card_univ, nsmul_one] at opt
    have le := deletion_bound G T; unfold deficiency at le; push_cast at le
    exact_mod_cast (show ((isolates G T).card : ℝ) ≤ T.card by linarith)
  · intro all
    have zero : (deficiency G S : ℝ) ≤ 0 := by
      unfold deficiency; push_cast; exact sub_nonpos.mpr (by exact_mod_cast all S)
    obtain ⟨f, _, hf, _, eq, _⟩ := half_integral_certificates G
    refine ⟨f, hf, fun i => ?_⟩
    apply le_antisymm (hf.2.2.2 i); by_contra! lt
    have strict := Finset.sum_lt_sum (s := (univ : Finset V)) (fun j _ => hf.2.2.2 j)
      ⟨i, mem_univ _, lt⟩
    simp only [sum_const, card_univ, nsmul_one] at strict; unfold value at eq; linarith

/-- **Executable maximum deficiency.** Enumerating vertex deletions and maximizing their
signed deficiencies gives a finite algorithm, without optimizing over real edge weights.
This definition makes no claim of polynomial running time.

Source: Behrend, O and West, [§1, p. 3](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=3),
for the maximum over deletion sets. -/
@[expose] public def maxDeficiency [DecidableEq V] [DecidableRel G.Adj] : ℤ :=
  univ.sup' ⟨∅, mem_univ _⟩ (deficiency G)

/-- **Exact computation of the fractional matching number.** Subtract the maximum signed
deficiency from the vertex count and divide by two. Maximization uses only integer
arithmetic, so an odd difference gives a genuinely nonintegral optimum.

Sources:
- Scheinerman and Ullman, *Fractional Graph Theory*, Theorem 2.2.6, as stated by
  [Choi, Kim and O, Theorem 2, p. 3](https://arxiv.org/pdf/1512.07595v1#page=3), give the formula.
- Behrend, O and West, [§1, p. 3](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=3), use the signed
  isolate deficiency and state the same formula.
  Taking the finite maximum computes its deficiency term. -/
public theorem number_eq [DecidableEq V] [DecidableRel G.Adj] :
    number G = ((Fintype.card V : ℝ) - maxDeficiency G) / 2 := by
  obtain ⟨S, mx, eq⟩ := fractional_berge_tutte G
  have h : maxDeficiency G = deficiency G S := le_antisymm (sup'_le _ _ (fun T _ => mx T))
    (le_sup' (deficiency G) (mem_univ S))
  rw [h]; linarith

/-- **A permutation certificate for fractional perfection.** A graph has a fractional
matching of load one at every vertex if and only if one can permute the vertices so
every vertex goes to a neighbor. Such a permutation may use a two-cycle (an isolated
matching edge in its cycle decomposition), not just cycles of length at least three.

Source: Scheinerman and Ullman, *Fractional Graph Theory*, Proposition 2.2.2, as stated by
[Choi, Kim and O, Proposition 3, p. 3](https://arxiv.org/pdf/1512.07595v1#page=3), characterize fractional perfection by a spanning
collection of edges and cycles. An edge gives a two-cycle and each longer cycle can be oriented;
the cycles of a neighbor permutation give such a collection in return. -/
public theorem perfect_iff_neighbor_perm :
    (∃ f : V → V → ℝ, Feasible G f ∧ ∀ i, ∑ j, f i j = 1) ↔
      ∃ p : Equiv.Perm V, ∀ i, G.Adj i (p i) := by
  classical
  constructor
  · rintro ⟨f, hf, sat⟩
    have hall := finiteRelationHall_of_fractionalWeights G.Adj f hf.1 hf.2.2.1
      (fun i ↦ (sat i).ge) (fun i ↦ by
        calc ∑ j, f j i = ∑ j, f i j := sum_congr rfl fun j _ ↦ hf.2.1 j i
             _ ≤ 1 := (sat i).le)
    obtain ⟨p, inj, adj⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective G.Adj).mp hall
    exact ⟨Equiv.ofBijective p inj.bijective_of_finite, adj⟩
  · rintro ⟨p, edge⟩
    apply (perfect_iff_deletions G).mpr
    intro S
    apply card_le_card_of_injOn p
    · intro i hi; exact (mem_filter.mp hi).2.2 _ (edge i)
    · exact p.injective.injOn

/-- **Degree bounds of Behrend, O and West.** If every degree is between $d$ and $D$,
then $d(n-\nu_f)\le m\le D\nu_f$, where $m$ is the number of undirected edges. This
multiplicative form needs no positivity assumption and remains valid with isolates.
No characterization of equality is asserted.

Source: Behrend, O and West, [Theorem 1 and (4), pp. 3–4](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=4),
give the degree bounds for positive minimum degree. The multiplicative statement with arbitrary
degree bounds follows by summing prices and complementary prices, also when the lower bound is zero.
-/
public theorem degree_bounds [DecidableRel G.Adj] (d D : ℕ)
    (lo : ∀ i, d ≤ G.degree i) (hi : ∀ i, G.degree i ≤ D) :
    d * ((Fintype.card V : ℝ) - number G) ≤ G.edgeFinset.card ∧
      (G.edgeFinset.card : ℝ) ≤ D * number G := by
  classical
  obtain ⟨_, y, _, cover, _, optY, _, half, _⟩ := half_integral_certificates G
  have rangeY (i : V) : y i ≤ 1 := by rcases half i with eq | eq | eq <;> norm_num [eq]
  let w (i j : V) := bit (G.Adj i j)
  have row (i : V) : ∑ j, w i j = (G.degree i : ℝ) := by
    rw [show (∑ j, w i j) = ((univ.filter (G.Adj i)).card : ℝ) from bit_sum _]
    congr 2; ext j; simp
  have handshake : (∑ i, (G.degree i : ℝ)) = 2 * G.edgeFinset.card := by
    exact_mod_cast G.sum_degrees_eq_twice_card_edges
  have exchange (z : V → ℝ) : (∑ i, ∑ j, w i j * (z i + z j)) = 2 * ∑ i, G.degree i * z i := by
    have trans : (∑ i, ∑ j, w i j * z j) = ∑ i, ∑ j, w i j * z i := by
      rw [sum_comm]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
        rw [show w j i = w i j from congrArg bit (propext (G.adj_comm j i))]
    simp only [mul_add, sum_add_distrib, trans, ← sum_mul, row, two_mul]
  have comp (i j : V) : w i j * ((1 - y i) + (1 - y j)) ≤ w i j := by
    by_cases h : G.Adj i j
    · have := cover.2 i j h; simp [w, bit, h]; linarith
    · simp [w, bit, h]
  have dir (i j : V) : w i j ≤ w i j * (y i + y j) := by
    by_cases h : G.Adj i j <;> simp [w, bit, h, cover.2 i j]
  have a := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => comp i j
  have b := sum_le_sum (s := univ) fun i _ => sum_le_sum (s := univ) fun j _ => dir i j
  rw [exchange (fun i => 1 - y i)] at a; rw [exchange y] at b
  simp only [row, handshake] at a b
  have c := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right
    (show (d : ℝ) ≤ G.degree i by exact_mod_cast lo i) (sub_nonneg.mpr (rangeY i))
  have e := sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_right
    (show (G.degree i : ℝ) ≤ D by exact_mod_cast hi i) (cover.1 i)
  rw [← mul_sum, sum_sub_distrib, ← optY] at c; rw [← mul_sum, ← optY] at e
  simp only [sum_const, card_univ, nsmul_one] at c; constructor <;> linarith

/-- **Fractional matching bound from the two degree extremes.** If each degree lies between
$d$ and $D$ and their sum is positive, then the fractional matching number is at least
$dn/(d+D)$. This is a lower bound, not an assertion that the graph is biregular.

Source: Behrend, O and West, [Corollary 2, p. 4](https://dwest.web.illinois.edu/pubs/fracmat.pdf#page=4),
give the numerical bound and an equality classification for positive minimum degree. Here the
inequality follows from the multiplicative bounds also for $d=0$ when $d+D>0$. -/
public theorem degree_ratio [DecidableRel G.Adj] (d D : ℕ) (pos : 0 < d + D)
    (lo : ∀ i, d ≤ G.degree i) (hi : ∀ i, G.degree i ≤ D) :
    d * (Fintype.card V : ℝ) / (d + D) ≤ number G := by
  obtain ⟨a, b⟩ := degree_bounds G d D lo hi
  apply (div_le_iff₀ (by exact_mod_cast pos : (0 : ℝ) < d + D)).mpr
  linarith

end SimpleGraph.FractionalMatching
