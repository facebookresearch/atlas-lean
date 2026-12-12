/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family

/-!
# Statements for reservoirs (Section 10)

`Prop`-valued statements of Proposition 10.3 and Lemmas 10.4 and 10.6 of D. Y. Kang,
T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*,
Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698), numbered as in arXiv v2. For a linear
hypergraph $H$, $G = H^{(2)}$ is `twoEdges id H`, $G'$ is `nearFullGraph id H ε`, and
$H_{\mathrm{reg}}$ is `(regEdge, regIndex H)`. The logarithm is the natural logarithm.

## Main definitions

* `Prop103Statement`, `Lemma104Statement`, `Lemma106Statement`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology

/-- **Proposition 10.3 (a pseudorandom reservoir and an absorber).** Let
$\xi, \varepsilon, \rho \in (0, 1)$. For every sufficiently large $n$, every linear hypergraph
$H$ on $n$ vertices and every collection $\mathcal V$ of vertex sets with
$|\mathcal V| \le n^{\log n}$, there is $R_{\mathrm{rnd}} \subseteq E(G)$ such that
$R_{\mathrm{rnd}} \cap E(G')$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$
and lower $(\rho, \xi, G')$-regular, and $R_{\mathrm{rnd}}$ is a
$(\rho, \xi, \varepsilon, \mathcal V)$-pseudorandom reservoir. (Hierarchy
$0 < 1/n_0 \ll \xi, \varepsilon, \rho < 1$.) -/
def Prop103Statement : Prop :=
  ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H →
  ∀ 𝒱 : Finset (Finset V), (𝒱.card : ℝ) ≤ (n : ℝ) ^ Real.log n →
  ∃ Rrnd ⊆ twoEdges id H,
    IsAbsorber id H 𝒱 (Rrnd ∩ nearFullGraph id H ε) ρ ξ ξ ε ∧
    IsLowerReg (Rrnd ∩ nearFullGraph id H ε) (nearFullGraph id H ε) ρ ξ ∧
    IsPseudorandomReservoir H 𝒱 Rrnd ρ ξ ε

/-- **Lemma 10.4 (a regularising reservoir).** For constants
$0 < 1/n_0 \ll \xi \ll \varepsilon \ll \rho \ll 1$ and $n \ge n_0$: let $H$ be a
$(\rho, \varepsilon)$-full linear hypergraph on $n$ vertices and $\mathcal V$ a collection of
vertex sets with $|\mathcal V| \le n^{\log n}$ and $V(H) \in \mathcal V$. Then for every
$(\rho/2, \xi, \xi, \varepsilon)$-absorber $R_{\mathrm{abs}}$ for $\mathcal V$ there is a
$(\rho, \xi, \varepsilon, R_{\mathrm{abs}}, \mathcal V)$-regularising reservoir
$R_{\mathrm{reg}} \subseteq E(G) \setminus R_{\mathrm{abs}}$. -/
def Lemma104Statement : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → IsFull H ρ ε →
  ∀ 𝒱 : Finset (Finset V), (𝒱.card : ℝ) ≤ (n : ℝ) ^ Real.log n → univ ∈ 𝒱 →
  ∀ Rabs : Finset (Finset V), IsAbsorber id H 𝒱 Rabs (ρ / 2) ξ ξ ε →
  ∃ Rreg, IsRegularisingReservoir H 𝒱 Rabs Rreg ρ ξ ε

/-- **Lemma 10.6 (regularising lemma).** For constants
$0 < 1/n_0 \ll \xi, 1/r_1 \ll \beta, \varepsilon, \rho \ll 1$ and $n \ge n_0$: let $H$ be a
linear hypergraph on $n$ vertices, $\mathcal V$ a collection of vertex sets with
$V(H) \in \mathcal V$, and $R_{\mathrm{res}} \subseteq E(G)$ either (i) a
$(\rho, \xi, \varepsilon, \mathcal V)$-reservoir of Type $A_1$ or $A_2$, or (ii) one of
Type $B$ with $3\rho \le \varepsilon$. Then there is $H' \subseteq H_{\mathrm{reg}}$ obtained
from $H_{\mathrm{small}} \setminus R_{\mathrm{res}}$ by adding singleton edges with
$d_{H'}(w) = (1 - \rho)(n - 1 \pm \beta n)$ for every vertex $w$. -/
def Lemma106Statement : Prop :=
  ∀ᶠ p : ℝ × ℝ × ℝ in 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ) ×ˢ 𝓝[>] (0 : ℝ),
  ∀ᶠ q : ℝ × ℕ in 𝓝[>] (0 : ℝ) ×ˢ atTop, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H →
  ∀ 𝒱 : Finset (Finset V), univ ∈ 𝒱 → ∀ Rres : Finset (Finset V), Rres ⊆ twoEdges id H →
    (IsReservoirA1 H 𝒱 Rres p.2.2 q.1 p.2.1 ∨ IsReservoirA2 H 𝒱 Rres p.2.2 q.1 p.2.1 ∨
      (IsReservoirB H 𝒱 Rres p.2.2 q.1 p.2.1 ∧ 3 * p.2.2 ≤ p.2.1)) →
  ∃ s' ⊆ regIndex H,
    (∀ e, Sum.inl e ∈ s' ↔ e ∈ smallEdges H q.2 ∧ e ∉ Rres) ∧
    ∀ w, |(mdegree regEdge s' w : ℝ) - (1 - p.2.2) * (n - 1)| ≤ (1 - p.2.2) * (p.1 * n)

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
