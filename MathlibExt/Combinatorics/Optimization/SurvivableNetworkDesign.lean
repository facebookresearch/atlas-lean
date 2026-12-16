/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.EndpointMapMultigraph
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Fintype.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Multiset.Filter
import Mathlib.Tactic.Linarith
import MathlibExt.Combinatorics.EndpointMapMultigraph.CutSubmodular

/-!
# Skew-supermodular requirements and the survivable network design LP

A finite undirected multigraph on a finite vertex type `V` is given by an edge type `E` and two
endpoint maps `end₁ end₂ : E → V`; the cut `δ(S)` of a vertex set `S` is
`EndpointMapMultigraph.cut end₁ end₂ S`, the set of edges with exactly one endpoint in `S`. A
requirement function `f : Finset V → ℤ` is skew-supermodular (or weakly supermodular) when
`f ∅ = f univ = 0` and, for any two vertex sets `A` and `B`, `f A + f B ≤ f (A ∪ B) + f (A ∩ B)` or
`f A + f B ≤ f (A \ B) + f (B \ A)`.

The survivable network design problem with edge costs `c` and integer capacities `u` asks for an
integer vector `x` with `0 ≤ x e ≤ u e` and `f S ≤ ∑ e ∈ δ(S), x e` for every `S`, of least cost
`∑ e, c e * x e`; its cut-covering linear relaxation asks for a real vector with the same
constraints. Their optimal values are infima in the extended reals, `⊤` when there is no
solution.

## Main definitions

* `SurvivableNetworkDesign.IsSkewSupermodular`: skew-supermodular requirement functions.
* `SurvivableNetworkDesign.pairwiseRequirement`: the requirement `max {r a b : a ∈ S, b ∉ S}`.
* `SurvivableNetworkDesign.residualRequirement`: `f S` minus the number of edges of an edge
  multiset in `δ(S)`.
* `SurvivableNetworkDesign.IsSolution`, `SurvivableNetworkDesign.optimalValue`: the integer
  problem and its optimal value.
* `SurvivableNetworkDesign.IsLPSolution`, `SurvivableNetworkDesign.lpOptimalValue`: the
  cut-covering linear relaxation and its optimal value.

## Main results

* `SurvivableNetworkDesign.isSkewSupermodular_pairwiseRequirement`: for symmetric `r`, the
  pairwise requirement is skew-supermodular.
* `SurvivableNetworkDesign.isSkewSupermodular_residualRequirement`: subtracting the cut counts
  of an edge multiset keeps a requirement function skew-supermodular.
* `SurvivableNetworkDesign.lpOptimalValue_le_optimalValue`: the optimal value of the linear
  relaxation is at most that of the integer problem.

## Implementation notes

The definitions take arbitrary real costs `c`, integer capacities `u` and requirement functions
`f`, and arbitrary demands `r : V → V → ℕ`; the results say which hypotheses they need. In both
sources read, every edge is used at most once (`0 ≤ x e ≤ 1`); Williamson and Shmoys take the
costs nonnegative, and their residual requirement subtracts the cut counts of an edge set, where
here it subtracts those of an edge multiset, counting each edge with its multiplicity. A loop
never lies in a cut, and parallel edges are distinct elements of `E`.

The pairwise requirement is skew-supermodular by the argument of Williamson and Shmoys: it is
symmetric under complement, `f (X ∪ Y) ≤ max (f X) (f Y)` for all `X` and `Y`, and the four
inequalities these give for `A`, `B`, `A ∩ B`, `A ∪ B`, `A \ B` and `B \ A` imply one of the two
inequalities. The residual requirement is skew-supermodular because the weighted cut function is
submodular and posimodular (`EndpointMapMultigraph.sum_cut_union_add_sum_cut_inter_le`,
`EndpointMapMultigraph.sum_cut_sdiff_add_sum_cut_sdiff_le`).

## References

* D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
  University Press, 2011, numbering of the electronic edition on the authors' website (the
  version read): §11.3 (pp. 297–300), with the integer program of p. 297, the linear program
  (11.17), Definition 11.19, Lemma 11.20, Algorithm 11.4 and Lemmas 11.22 and 11.23.
* L. C. Lau, R. Ravi and M. Singh, *Iterative Methods in Combinatorial Optimization*, Cambridge
  University Press, 2011, numbering of the draft of May 10, 2011, on L. C. Lau's website (the
  version read): Definition 2.3.10 (§2.3.3, p. 29), Exercise 2.10 (p. 31) and the linear
  program `LP_sndp` of §10.1.1 (p. 159).
-/

@[expose] public section

namespace SurvivableNetworkDesign

open EndpointMapMultigraph

/-- **Skew-supermodular set functions.** Let $V$ be a finite set. A function
$f : 2^V \to \mathbb{Z}$ is skew-supermodular (or weakly supermodular) if
$f(\emptyset) = f(V) = 0$ and for any two sets $A, B \subseteq V$,
$f(A) + f(B) \le f(A \cup B) + f(A \cap B)$ or
$f(A) + f(B) \le f(A \setminus B) + f(B \setminus A)$.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, numbering of the electronic edition on the authors' website (the version
read): Definition 11.19 (§11.3, p. 298). -/
def IsSkewSupermodular {V : Type*} [Fintype V] [DecidableEq V] (f : Finset V → ℤ) : Prop :=
  f ∅ = 0 ∧ f Finset.univ = 0 ∧ ∀ A B : Finset V,
    f A + f B ≤ f (A ∪ B) + f (A ∩ B) ∨ f A + f B ≤ f (A \ B) + f (B \ A)

/-- **Pairwise connectivity requirement.** Let $V$ be a finite set and let $r_{ab} \ge 0$ be
integers, for $a, b \in V$. The pairwise connectivity requirement of $r$ is the function
$f : 2^V \to \mathbb{Z}$ with $f(S) = \max \{ r_{ab} : a \in S,\ b \notin S \}$, read as $0$ when
there is no such pair, that is, when $S = \emptyset$ or $S = V$.

Source: introduced here, for the requirement $f(S) = \max_{i \in S,\, j \notin S} r_{ij}$ of
D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, numbering of the electronic edition on the authors' website (the version
read): the integer program of §11.3 (p. 297) and Lemma 11.20 (p. 298), which is stated there for
nonnegative integer connectivity requirements $r_{ij}$ of the pairs $i \ne j$ of vertices of an
undirected graph. -/
def pairwiseRequirement {V : Type*} [Fintype V] [DecidableEq V] (r : V → V → ℕ)
    (S : Finset V) : ℤ :=
  (((S ×ˢ Sᶜ).sup fun p => r p.1 p.2 : ℕ) : ℤ)

/-- **Residual requirement of an edge multiset.** Let $E$ be a finite set and
$\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected multigraph on $V$ in
which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$, with
$\delta(S)$ the set of edges with exactly one endpoint in $S$. For a function $f$ assigning an
integer $f(S)$ to each finite set $S \subseteq V$ and a multiset $F$ of edges, the residual
requirement is $f_F(S) = f(S) - |F \cap \delta(S)|$, where $|F \cap \delta(S)|$ is the number of
elements of $F$ in $\delta(S)$, counted with multiplicity.

Source: introduced here, for the function $f_i(S) = f(S) - |\delta(S) \cap F|$ of
D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, numbering of the electronic edition on the authors' website (the version
read): Algorithm 11.4 and Lemma 11.23 (§11.3, p. 299), which is stated there for sets
$F \subseteq E$ of edges. -/
noncomputable def residualRequirement {V E : Type*} [Fintype E] [DecidableEq E]
    (end₁ end₂ : E → V) (f : Finset V → ℤ) (F : Multiset E) (S : Finset V) : ℤ :=
  f S - ((F.filter (· ∈ cut end₁ end₂ S)).card : ℤ)

/-- **Solutions of the survivable network design problem.** Let $E$ be a finite set and
$\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected multigraph on $V$ in
which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$, with
$\delta(S)$ the set of edges with exactly one endpoint in $S$. For integer capacities
$u : E \to \mathbb{Z}$ and a requirement function $f$ assigning an integer $f(S)$ to each finite
set $S \subseteq V$, a solution of the survivable network design problem is an integer vector
$x \in \mathbb{Z}^E$ with $0 \le x_e \le u_e$ for every edge $e$ and
$\sum_{e \in \delta(S)} x_e \ge f(S)$ for every finite set $S \subseteq V$.

Source: introduced here, for the integer program of D. P. Williamson and D. B. Shmoys,
*The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the
electronic edition on the authors' website (the version read): §11.3 (p. 297), which is stated
there for $x_e \in \{0, 1\}$ and the requirement $f(S) = \max_{i \in S,\, j \notin S} r_{ij}$. -/
def IsSolution {V E : Type*} [Fintype E] (end₁ end₂ : E → V) (u : E → ℤ) (f : Finset V → ℤ)
    (x : E → ℤ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ u e) ∧ ∀ S : Finset V, f S ≤ ∑ e ∈ cut end₁ end₂ S, x e

/-- **Optimal value of the survivable network design problem.** Let $E$ be a finite set and
$\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected multigraph on $V$ in
which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$. For costs
$c : E \to \mathbb{R}$, integer capacities $u : E \to \mathbb{Z}$ and a requirement function $f$
assigning an integer $f(S)$ to each finite set $S \subseteq V$, the optimal value of the
survivable network design problem is the infimum, in the extended reals, of the cost
$\sum_{e \in E} c_e x_e$ over its solutions $x \in \mathbb{Z}^E$ (`IsSolution`); it is $\top$
when there is no solution.

Source: introduced here, for the integer program of D. P. Williamson and D. B. Shmoys,
*The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the
electronic edition on the authors' website (the version read): §11.3 (p. 297), which is stated
there for costs $c_e \ge 0$, $x_e \in \{0, 1\}$ and the requirement
$f(S) = \max_{i \in S,\, j \notin S} r_{ij}$. -/
noncomputable def optimalValue {V E : Type*} [Fintype E] (end₁ end₂ : E → V) (c : E → ℝ)
    (u : E → ℤ) (f : Finset V → ℤ) : EReal :=
  ⨅ (x : E → ℤ) (_ : IsSolution end₁ end₂ u f x), ((∑ e, c e * x e : ℝ) : EReal)

/-- **Solutions of the cut-covering LP of survivable network design.** Let $E$ be a finite set
and $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected multigraph on $V$
in which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$, with
$\delta(S)$ the set of edges with exactly one endpoint in $S$. For integer capacities
$u : E \to \mathbb{Z}$ and a requirement function $f$ assigning an integer $f(S)$ to each finite
set $S \subseteq V$, a solution of the cut-covering linear program is a real vector
$x \in \mathbb{R}^E$ with $0 \le x_e \le u_e$ for every edge $e$ and
$\sum_{e \in \delta(S)} x_e \ge f(S)$ for every finite set $S \subseteq V$.

Source: introduced here, for the linear program (11.17) of D. P. Williamson and D. B. Shmoys,
*The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the
electronic edition on the authors' website (the version read): §11.3 (p. 298), which is stated
there for $0 \le x_e \le 1$. -/
def IsLPSolution {V E : Type*} [Fintype E] (end₁ end₂ : E → V) (u : E → ℤ) (f : Finset V → ℤ)
    (x : E → ℝ) : Prop :=
  (∀ e, 0 ≤ x e ∧ x e ≤ u e) ∧ ∀ S : Finset V, (f S : ℝ) ≤ ∑ e ∈ cut end₁ end₂ S, x e

/-- **Optimal value of the cut-covering LP of survivable network design.** Let $E$ be a finite
set and $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected multigraph on
$V$ in which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and $\mathrm{end}_2(e)$. For
costs $c : E \to \mathbb{R}$, integer capacities $u : E \to \mathbb{Z}$ and a requirement
function $f$ assigning an integer $f(S)$ to each finite set $S \subseteq V$, the optimal value of
the cut-covering linear program is the infimum, in the extended reals, of the cost
$\sum_{e \in E} c_e x_e$ over its solutions $x \in \mathbb{R}^E$ (`IsLPSolution`); it is $\top$
when there is no solution.

Source: introduced here, for the linear program (11.17) of D. P. Williamson and D. B. Shmoys,
*The Design of Approximation Algorithms*, Cambridge University Press, 2011, numbering of the
electronic edition on the authors' website (the version read): §11.3 (p. 298), which is stated
there for costs $c_e \ge 0$ and $0 \le x_e \le 1$. -/
noncomputable def lpOptimalValue {V E : Type*} [Fintype E] (end₁ end₂ : E → V) (c : E → ℝ)
    (u : E → ℤ) (f : Finset V → ℤ) : EReal :=
  ⨅ (x : E → ℝ) (_ : IsLPSolution end₁ end₂ u f x), ((∑ e, c e * x e : ℝ) : EReal)

-- The pairwise requirement is unchanged by taking complements, for symmetric demands.
private theorem pairwiseRequirement_compl {V : Type*} [Fintype V] [DecidableEq V]
    {r : V → V → ℕ} (hr : ∀ a b, r a b = r b a) (S : Finset V) :
    pairwiseRequirement r Sᶜ = pairwiseRequirement r S := by
  unfold pairwiseRequirement
  congr 1
  rw [compl_compl]
  apply le_antisymm
  · refine Finset.sup_le fun p hp => ?_
    rw [Finset.mem_product] at hp
    have h := Finset.le_sup (f := fun p : V × V => r p.1 p.2)
      (Finset.mem_product.mpr ⟨hp.2, hp.1⟩ : (p.2, p.1) ∈ S ×ˢ Sᶜ)
    simp only at h ⊢
    rw [hr]
    exact h
  · refine Finset.sup_le fun p hp => ?_
    rw [Finset.mem_product] at hp
    have h := Finset.le_sup (f := fun p : V × V => r p.1 p.2)
      (Finset.mem_product.mpr ⟨hp.2, hp.1⟩ : (p.2, p.1) ∈ Sᶜ ×ˢ S)
    simp only at h ⊢
    rw [hr]
    exact h

-- The pairwise requirement of a union is at most the larger of the two requirements.
private theorem pairwiseRequirement_union_le {V : Type*} [Fintype V] [DecidableEq V]
    (r : V → V → ℕ) (X Y : Finset V) :
    pairwiseRequirement r (X ∪ Y) ≤ max (pairwiseRequirement r X) (pairwiseRequirement r Y) := by
  unfold pairwiseRequirement
  rw [← Nat.cast_max, Nat.cast_le]
  refine Finset.sup_le fun p hp => ?_
  rw [Finset.mem_product, Finset.mem_union, Finset.mem_compl, Finset.mem_union, not_or] at hp
  rcases hp.1 with hX | hY
  · exact le_max_of_le_left (Finset.le_sup (f := fun p : V × V => r p.1 p.2)
      (Finset.mem_product.mpr ⟨hX, Finset.mem_compl.mpr hp.2.1⟩))
  · exact le_max_of_le_right (Finset.le_sup (f := fun p : V × V => r p.1 p.2)
      (Finset.mem_product.mpr ⟨hY, Finset.mem_compl.mpr hp.2.2⟩))

/-- **Pairwise connectivity requirements are skew-supermodular.** Let $V$ be a finite set and let
$r_{ab} = r_{ba} \ge 0$ be integers, for $a, b \in V$. Then the function
$f(S) = \max \{ r_{ab} : a \in S,\ b \notin S \}$, read as $0$ when there is no such pair, is
skew-supermodular: $f(\emptyset) = f(V) = 0$, and for any two sets $A, B \subseteq V$,
$f(A) + f(B) \le f(A \cup B) + f(A \cap B)$ or
$f(A) + f(B) \le f(A \setminus B) + f(B \setminus A)$.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, numbering of the electronic edition on the authors' website (the version
read): Lemma 11.20 (§11.3, p. 298), with its proof; also L. C. Lau, R. Ravi and M. Singh,
*Iterative Methods in Combinatorial Optimization*, Cambridge University Press, 2011, numbering of
the draft of May 10, 2011, on L. C. Lau's website: Exercise 2.10 (p. 31). -/
theorem isSkewSupermodular_pairwiseRequirement {V : Type*} [Fintype V] [DecidableEq V]
    {r : V → V → ℕ} (hr : ∀ a b, r a b = r b a) :
    IsSkewSupermodular (pairwiseRequirement r) := by
  refine ⟨by simp [pairwiseRequirement], by simp [pairwiseRequirement], fun A B => ?_⟩
  have h1 := pairwiseRequirement_union_le r (A \ B) (A ∩ B)
  rw [Finset.sdiff_union_inter] at h1
  have hA : B \ A ∪ (A ∪ B)ᶜ = Aᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    tauto
  have hB : A \ B ∪ (A ∪ B)ᶜ = Bᶜ := by
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_compl]
    tauto
  have h2 := pairwiseRequirement_union_le r (B \ A) (A ∪ B)ᶜ
  rw [hA, pairwiseRequirement_compl hr, pairwiseRequirement_compl hr] at h2
  have h3 := pairwiseRequirement_union_le r (B \ A) (B ∩ A)
  rw [Finset.sdiff_union_inter, Finset.inter_comm] at h3
  have h4 := pairwiseRequirement_union_le r (A \ B) (A ∪ B)ᶜ
  rw [hB, pairwiseRequirement_compl hr, pairwiseRequirement_compl hr] at h4
  rw [le_max_iff] at h1 h2 h3 h4
  omega

-- The residual requirement subtracts the sum, over the cut, of the multiplicities in `F`.
private theorem residualRequirement_eq {V E : Type*} [Fintype E] [DecidableEq E]
    (end₁ end₂ : E → V) (f : Finset V → ℤ) (F : Multiset E) (S : Finset V) :
    residualRequirement end₁ end₂ f F S = f S - ∑ e ∈ cut end₁ end₂ S, (F.count e : ℤ) := by
  rw [residualRequirement]
  congr 1
  rw [← Multiset.sum_count_eq_card (s := cut end₁ end₂ S)
    fun a ha => (Multiset.mem_filter.mp ha).2, Nat.cast_sum]
  exact Finset.sum_congr rfl fun e he => by rw [Multiset.count_filter_of_pos he]

/-- **Residual requirements of skew-supermodular functions are skew-supermodular.** Let $E$ be a
finite set and $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected
multigraph on a finite set $V$ in which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and
$\mathrm{end}_2(e)$, with $\delta(S)$ the set of edges with exactly one endpoint in $S$. If
$f : 2^V \to \mathbb{Z}$ is skew-supermodular and $F$ is a multiset of edges, then the residual
requirement $f_F(S) = f(S) - |F \cap \delta(S)|$, with the elements of $F$ in $\delta(S)$ counted
with multiplicity, is skew-supermodular.

Source: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, numbering of the electronic edition on the authors' website (the version
read): Lemma 11.23 (§11.3, pp. 299–300), which is stated there for sets $F \subseteq E$ of
edges; the case of multisets is derived here by the same proof, from Lemma 11.22 with $z_e$ the
multiplicity of $e$ in $F$. -/
theorem isSkewSupermodular_residualRequirement {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {f : Finset V → ℤ} (hf : IsSkewSupermodular f)
    (end₁ end₂ : E → V) (F : Multiset E) :
    IsSkewSupermodular (residualRequirement end₁ end₂ f F) := by
  have hz : ∀ e, (0 : ℤ) ≤ F.count e := fun e => Int.natCast_nonneg _
  have hempty : cut end₁ end₂ (∅ : Finset V) = ∅ := by
    ext e
    simp
  have huniv : cut end₁ end₂ (Finset.univ : Finset V) = ∅ := by
    ext e
    simp
  refine ⟨?_, ?_, fun A B => ?_⟩
  · rw [residualRequirement_eq, hempty, Finset.sum_empty, hf.1, sub_zero]
  · rw [residualRequirement_eq, huniv, Finset.sum_empty, hf.2.1, sub_zero]
  · simp only [residualRequirement_eq]
    have hsub := sum_cut_union_add_sum_cut_inter_le end₁ end₂ hz A B
    have hpos := sum_cut_sdiff_add_sum_cut_sdiff_le end₁ end₂ hz A B
    rcases hf.2.2 A B with h | h
    · left
      linarith
    · right
      linarith

/-- **The cut-covering LP value is at most the survivable network design optimum.** Let $E$ be a
finite set and $\mathrm{end}_1, \mathrm{end}_2 : E \to V$ be maps, viewed as an undirected
multigraph on $V$ in which each edge $e \in E$ has endpoints $\mathrm{end}_1(e)$ and
$\mathrm{end}_2(e)$. For costs $c : E \to \mathbb{R}$, integer capacities $u : E \to \mathbb{Z}$
and a requirement function $f$ assigning an integer $f(S)$ to each finite set $S \subseteq V$, the
optimal value of the cut-covering linear program (`lpOptimalValue`) is at most the optimal value
of the survivable network design problem (`optimalValue`), both taken in the extended reals.

Source: derived here, from the inclusion of the integer solutions among the real ones;
D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, numbering of the electronic edition on the authors' website (the version
read), call the linear program of §11.3 (p. 297) the linear programming relaxation of the integer
program. -/
theorem lpOptimalValue_le_optimalValue {V E : Type*} [Fintype E] (end₁ end₂ : E → V)
    (c : E → ℝ) (u : E → ℤ) (f : Finset V → ℤ) :
    lpOptimalValue end₁ end₂ c u f ≤ optimalValue end₁ end₂ c u f := by
  refine le_iInf₂ fun x hx => ?_
  refine iInf₂_le (fun e => (x e : ℝ))
    ⟨fun e => ⟨Int.cast_nonneg (hx.1 e).1, Int.cast_le.mpr (hx.1 e).2⟩, fun S => ?_⟩
  have h : ((f S : ℤ) : ℝ) ≤ ((∑ e ∈ cut end₁ end₂ S, x e : ℤ) : ℝ) := Int.cast_le.mpr (hx.2 S)
  rw [Int.cast_sum] at h
  exact h

end SurvivableNetworkDesign
