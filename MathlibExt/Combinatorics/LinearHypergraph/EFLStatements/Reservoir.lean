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

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Proposition 10.3** (a pseudorandom reservoir and an absorber).
Let $\xi, \varepsilon, \rho \in (0, 1)$. There is $n_0$ such that for every $n \ge n_0$ the
following holds. Let $H$ be a linear hypergraph on a finite vertex set $V$ with $|V| = n$ and let
$\mathcal V$ be a family of subsets of $V$ with $|\mathcal V| \le n^{\log n}$ ($\log$ is the natural
logarithm). Then there is $R_{\mathrm{rnd}} \subseteq G$ such that

- $R_{\mathrm{rnd}} \cap G'$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$;
- $R_{\mathrm{rnd}} \cap G'$ is lower $(\rho, \xi, G')$-regular:
  $e_{G' \cap R_{\mathrm{rnd}}}(S, T) \ge \rho \, e_{G'}(S, T) - \xi |S| |T|$ for all disjoint
  $S, T \subseteq V$ with $|S|, |T| \ge \xi n$;
- $R_{\mathrm{rnd}}$ is a $(\rho, \xi, \varepsilon, \mathcal V)$-pseudorandom reservoir
  (Definition 10.1): $R_{\mathrm{rnd}} \subseteq G$,
  $|d_{R_{\mathrm{rnd}}}(v) - \rho \, d_G(v)| \le \xi n$ for every vertex $v$, and
  $R_{\mathrm{rnd}} \cap G'$ is a $(\rho, \xi, \xi, \varepsilon)$-absorber for $\mathcal V$.

Here $G = H^{(2)}$ is the graph of the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 -
\varepsilon) n\}$, and $G'$ is the set of edges of $G$ that meet $U$. A set $R$ of two-element sets
is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of vertex sets
(Definition 7.2) if $R \subseteq G'$; for every $X \in \mathcal V$ and every vertex $v$, $\bigl|
|N_R(v) \cap X| - \rho |N_{G'}(v) \cap X| \bigr| \le \gamma n$ and $\bigl| |N_R(v) \setminus X| -
\rho |N_{G'}(v) \setminus X| \bigr| \le \gamma n$, where $N_R(v) = \{u : \{u, v\} \in R\}$; and for
all disjoint $S, T \subseteq V$ with $|S|, |T| \ge \xi n$, $e_{G' \cap R}(S, T) \le \rho \,
e_{G'}(S, T) + \xi |S| |T|$, where $e_F(S, T)$ is the number of pairs $(x, y) \in S \times T$ with
$\{x, y\} \in F$. (The paper's hierarchy is $0 < 1/n_0 \ll \xi, \varepsilon, \rho < 1$.)

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Proposition 10.3)][kang2023efl]. -/
def Prop103Statement : Prop :=
  ∀ ξ ∈ Set.Ioo (0 : ℝ) 1, ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H →
  ∀ 𝒱 : Finset (Finset V), (𝒱.card : ℝ) ≤ (n : ℝ) ^ Real.log n →
  ∃ Rrnd ⊆ twoEdges id H,
    IsAbsorber id H 𝒱 (Rrnd ∩ nearFullGraph id H ε) ρ ξ ξ ε ∧
    IsLowerReg (Rrnd ∩ nearFullGraph id H ε) (nearFullGraph id H ε) ρ ξ ∧
    IsPseudorandomReservoir H 𝒱 Rrnd ρ ξ ε

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 10.4** (a regularising reservoir). With the paper's
hierarchy $0 < 1/n_0 \ll \xi \ll \varepsilon \ll \rho \ll 1$, that is, for every sufficiently small
$\rho > 0$, then every sufficiently small $\varepsilon > 0$, then every sufficiently small $\xi >
0$, and then every sufficiently large $n$, the following holds. Let $H$ be a linear hypergraph on a
finite vertex set $V$ with $|V| = n$ that is $(\rho, \varepsilon)$-full (Definition 2.2: at least
$(1 - 10\varepsilon) n$ vertices $v$ have $d_G(v) \ge (1 - \varepsilon) n$ and at least $(\rho -
15\varepsilon) n$ vertices $v$ have $d_G(v) = n - 1$), and let $\mathcal V$ be a family of subsets
of $V$ with $|\mathcal V| \le n^{\log n}$ ($\log$ is the natural logarithm) and $V \in \mathcal V$.
Then for every $(\rho/2, \xi, \xi, \varepsilon)$-absorber $R_{\mathrm{abs}}$ for $\mathcal V$ there
is a $(\rho, \xi, \varepsilon, R_{\mathrm{abs}}, \mathcal V)$-regularising reservoir
$R_{\mathrm{reg}}$ (Definition 10.1): $R_{\mathrm{reg}} \subseteq G \setminus R_{\mathrm{abs}}$, and
$R_{\mathrm{res}} = R_{\mathrm{abs}} \cup R_{\mathrm{reg}}$ satisfies (R1)
$|d_{R_{\mathrm{res}}}(v) - \rho \, d_G(v)| \le \xi n$ for every $v \in U$ and (R2) $\max(\rho \,
d_G(w), (\rho - 20\varepsilon) n) \le d_{R_{\mathrm{res}}}(w) \le \rho (1 - \varepsilon) n + \xi n$
for every vertex $w \notin U$.

Here $G = H^{(2)}$ is the graph of
the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 - \varepsilon) n\}$, and $G'$ is the
set of edges of $G$ that meet $U$. A set $R$ of two-element
sets is a $(\rho, \gamma, \xi, \varepsilon)$-absorber for a family $\mathcal V$ of vertex sets
(Definition 7.2) if $R \subseteq G'$; for every $X \in \mathcal V$ and every vertex $v$,
$\bigl| |N_R(v) \cap X| - \rho |N_{G'}(v) \cap X| \bigr| \le \gamma n$ and
$\bigl| |N_R(v) \setminus X| - \rho |N_{G'}(v) \setminus X| \bigr| \le \gamma n$, where
$N_R(v) = \{u : \{u, v\} \in R\}$; and for all disjoint $S, T \subseteq V$ with
$|S|, |T| \ge \xi n$, $e_{G' \cap R}(S, T) \le \rho \, e_{G'}(S, T) + \xi |S| |T|$, where
$e_F(S, T)$ is the number of pairs $(x, y) \in S \times T$ with $\{x, y\} \in F$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 10.4)][kang2023efl]. -/
def Lemma104Statement : Prop :=
  ∀ᶠ ρ in 𝓝[>] (0 : ℝ), ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ H : Finset (Finset V), IsLinear H → IsFull H ρ ε →
  ∀ 𝒱 : Finset (Finset V), (𝒱.card : ℝ) ≤ (n : ℝ) ^ Real.log n → univ ∈ 𝒱 →
  ∀ Rabs : Finset (Finset V), IsAbsorber id H 𝒱 Rabs (ρ / 2) ξ ξ ε →
  ∃ Rreg, IsRegularisingReservoir H 𝒱 Rabs Rreg ρ ξ ε

/-- **Kang–Kelly–Kühn–Methuku–Osthus, Lemma 10.6** (regularising lemma). With the paper's hierarchy
$0 < 1/n_0 \ll \xi, 1/r_1 \ll \beta, \varepsilon, \rho \ll 1$, that is, for all sufficiently
small $\beta, \varepsilon, \rho > 0$ (jointly), then every sufficiently small $\xi > 0$ together
with every sufficiently large integer $r_1$, and then every sufficiently large $n$, the
following holds. Let $H$ be a linear hypergraph on a finite vertex set $V$ with $|V| = n$, let
$\mathcal V$ be a family of subsets of $V$ with $V \in \mathcal V$, and let
$R_{\mathrm{res}} \subseteq G$ be either (i) a $(\rho, \xi, \varepsilon, \mathcal V)$-reservoir
of Type $A_1$ or of Type $A_2$, or (ii) a $(\rho, \xi, \varepsilon, \mathcal V)$-reservoir of
Type $B$ with $3\rho \le \varepsilon$ (Definition 10.2). Let $H_{\mathrm{reg}}$ be the
multi-hypergraph consisting of $H$ together with $\max(0, n - 3 - d_H(w))$ singleton edges
$\{w\}$ at each vertex $w$ (Definition 10.5). Then there is a sub-multi-hypergraph
$H' \subseteq H_{\mathrm{reg}}$ whose edges from $H$ are exactly the edges $e \in H$ with
$|e| \le r_1$ and $e \notin R_{\mathrm{res}}$, the rest being singleton edges of
$H_{\mathrm{reg}}$, such that every vertex $w$ satisfies
$|d_{H'}(w) - (1 - \rho)(n - 1)| \le (1 - \rho) \beta n$, that is,
$d_{H'}(w) = (1 - \rho)(n - 1 \pm \beta n)$.

Here $G = H^{(2)}$ is the graph of the two-vertex edges of $H$, $U = \{v \in V : d_G(v) \ge (1 -
\varepsilon) n\}$, and $G'$ is the set of edges of $G$ that meet $U$. A Type $A_1$ reservoir is a
pseudorandom reservoir (Definition 10.1); a Type $A_2$ reservoir is $R_{\mathrm{abs}} \cup
R_{\mathrm{reg}}$ with $R_{\mathrm{abs}}$ a $(\rho/2, \xi, \xi, \varepsilon)$-absorber for $\mathcal
V$ that is lower $(\rho/2, \xi, G')$-regular and $R_{\mathrm{reg}}$ a $(\rho, \xi, \varepsilon,
R_{\mathrm{abs}}, \mathcal V)$-regularising reservoir; a Type $B$ reservoir is a $(\rho, \xi, \xi,
\varepsilon)$-absorber for $\mathcal V$.

Source: [D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász
conjecture* (Lemma 10.6)][kang2023efl]. -/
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
