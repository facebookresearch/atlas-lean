/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Family
public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import MathlibExt.Combinatorics.LinearHypergraph.Counting

/-!
# Statements of the tools of the Erdős–Faber–Lovász proof (Section 4 and (2.2))

`Prop`-valued statements of the results of Section 4 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618 (arXiv:2101.04698), numbered as in arXiv v2. Other modules take them as
hypotheses and prove them separately.

## Encoding of the constant hierarchies

The paper's "$0 < a \ll b$" means that the result holds for all $a \le f(b)$ for some
function $f$. A constant group followed by "$\ll 1$" is quantified by
`∀ᶠ x in 𝓝[>] 0` (for a real constant) or `∀ᶠ r in atTop` (for a constant written $1/r$),
comma groups use product filters, constants are bound from right to left, and a group followed
by "$< 1$" or "$\le 1$" is quantified universally. The number of vertices comes last as
`∀ᶠ n in atTop, ∀ V, Fintype.card V = n → …`. The logarithm is the natural logarithm.

## Main definitions

* `Eq22Statement` ((2.2)), with its proof `eq22`.
* `Thm41Statement` (weighted Chernoff), `Thm42Statement` (Ehard–Glock–Joos),
  `Cor43Statement`, `Lemma44Statement`, `Lemma44ExactStatement`, `Thm45Statement` (Vizing),
  `Thm46Statement` (Kahn), `Thm46wStatement` (its case $D \ge \sqrt n$), with
  `thm46w_of_thm46`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Filter Finset Topology MeasureTheory ProbabilityTheory

/-- **(2.2).** For every $\alpha \in (0, 1)$ and every sufficiently large $n$, a linear
hypergraph on $n$ vertices has at most $2/\alpha$ edges with at least $\alpha n$ vertices
(Kang–Kelly–Kühn–Methuku–Osthus, (2.2)). -/
def Eq22Statement : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V],
    Fintype.card V = n → ∀ H : Finset (Finset V), IsLinear H →
    ((H.filter fun e => α * (n : ℝ) ≤ (e.card : ℝ)).card : ℝ) ≤ 2 / α

/-- **(2.2) holds.** -/
theorem eq22 : Eq22Statement := by
  intro α hα
  filter_upwards [eventually_ge_atTop ⌈(2 + α) / α ^ 2⌉₊] with n hn V _ _ hV H hH
  subst hV
  apply hH.card_filter_le_two_div hα.1
  have hα2 : 0 < α ^ 2 := pow_pos hα.1 2
  have h1 : (2 + α) / α ^ 2 ≤ (Fintype.card V : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast hn)
  rw [div_le_iff₀ hα2] at h1
  linarith

/-- **Theorem 4.1 (weighted Chernoff inequality; Chung–Lu).** Let $X_1, \dots, X_m$ be
independent random variables with values in $\{0, 1\}$, let $c_i \ge 0$, let $C > 0$ with
$c_i \le C$ for all $i$, and let $X = \sum_i c_i X_i$. Then for every $t \ge 0$,
$\mathbb P(|X - \mathbb E X| \ge t) \le 2 \exp\bigl(-t^2 / (2C(\mathbb E X + t/3))\bigr)$.
The paper assumes $c_i > 0$ and $C = \max_i c_i$; allowing $c_i \ge 0$ and any upper bound
$C > 0$ is a (true) strengthening, since the bound increases with $C$. -/
def Thm41Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (m : ℕ)
    (X : Fin m → Ω → ℝ), iIndepFun X P → (∀ i, Measurable (X i)) →
    (∀ i, ∀ᵐ ω ∂P, X i ω = 0 ∨ X i ω = 1) → ∀ c : Fin m → ℝ, (∀ i, 0 ≤ c i) →
    ∀ C : ℝ, 0 < C → (∀ i, c i ≤ C) → ∀ t : ℝ, 0 ≤ t →
    P.real {ω | t ≤ |(∑ i, c i * X i ω) - ∫ x, (∑ i, c i * X i x) ∂P|} ≤
      2 * Real.exp (-(t ^ 2) / (2 * C * ((∫ x, (∑ i, c i * X i x) ∂P) + t / 3)))

/-- **Theorem 4.2 (Ehard–Glock–Joos).** Let $r \ge 2$ and $\varepsilon = 1/(1500 r^2)$. For
every sufficiently large $\Delta$: if $H$ is an $r$-uniform linear hypergraph with
$\Delta(H) \le \Delta$ and $e(H) \le \exp(\Delta^{\varepsilon^2})$, and $\mathcal F$ is a set
of vertex sets with $|\mathcal F| \le \exp(\Delta^{\varepsilon^2})$ and
$\sum_{v \in S} d_H(v) \ge \Delta^{26/25}$ for every $S \in \mathcal F$, then $H$ has a matching
$M_0$ with $|S \cap V(M_0)| = (1 \pm \Delta^{-\varepsilon^2}) \sum_{v \in S} d_H(v)/\Delta$
for every $S \in \mathcal F$. Here $\Delta$ is taken to be an integer. Only used to derive
Corollary 4.3. -/
def Thm42Statement : Prop :=
  ∀ r : ℕ, 2 ≤ r →
  let ε : ℝ := 1 / (1500 * (r : ℝ) ^ 2)
  ∀ᶠ Δ : ℕ in atTop, ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)),
    IsLinear H → (∀ e ∈ H, e.card = r) → (∀ v, degree H v ≤ Δ) →
    (H.card : ℝ) ≤ Real.exp ((Δ : ℝ) ^ (ε ^ 2)) →
  ∀ F : Finset (Finset V), (F.card : ℝ) ≤ Real.exp ((Δ : ℝ) ^ (ε ^ 2)) →
    (∀ S ∈ F, (Δ : ℝ) ^ (26 / 25 : ℝ) ≤ ∑ v ∈ S, (degree H v : ℝ)) →
  ∃ M ⊆ H, (M : Set (Finset V)).PairwiseDisjoint id ∧ ∀ S ∈ F,
    |((S ∩ M.biUnion id).card : ℝ) - (∑ v ∈ S, (degree H v : ℝ)) / Δ| ≤
      (Δ : ℝ) ^ (-(ε ^ 2)) * ((∑ v ∈ S, (degree H v : ℝ)) / Δ)

/-- **Corollary 4.3 (sparsified pseudorandom matching).** Let $r \ge 2$ and
$\kappa, \gamma \in (0, 1)$. For every sufficiently large $n$: if $H$ is an $r$-uniform linear
hypergraph on $n$ vertices in which every vertex has degree $(1 \pm \kappa) D$, where
$D \ge n^{1/100}$, and $\mathcal F$ is a set of vertex sets with
$|\mathcal F| \le n^{2 \log n}$, then $H$ has a matching $M$ with
$|S \setminus V(M)| = (\gamma \pm 4\kappa)|S|$ for every $S \in \mathcal F$ with
$|S| \ge D^{1/20}$. (Hierarchy $0 < 1/n_0 \ll 1/r, \kappa, \gamma < 1$.) -/
def Cor43Statement : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ κ ∈ Set.Ioo (0 : ℝ) 1, ∀ γ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (D : ℝ), IsLinear H → (∀ e ∈ H, e.card = r) →
    (n : ℝ) ^ (1 / 100 : ℝ) ≤ D → (∀ v, |(degree H v : ℝ) - D| ≤ κ * D) →
  ∀ F : Finset (Finset V), (F.card : ℝ) ≤ (n : ℝ) ^ (2 * Real.log n) →
  ∃ M ⊆ H, (M : Set (Finset V)).PairwiseDisjoint id ∧
    ∀ S ∈ F, D ^ (1 / 20 : ℝ) ≤ (S.card : ℝ) →
      |((S \ M.biUnion id).card : ℝ) - γ * S.card| ≤ 4 * κ * S.card

/-- **Lemma 4.4 (embedding into an almost regular uniform hypergraph).** Let $r \ge 3$. For
all sufficiently large $N$, $C$, $D$ (jointly): if $H$ is a linear multi-hypergraph on $N$
vertices with $\Delta(H) \le D$ whose edges are nonempty with at most $r$ vertices, then there
is an $r$-uniform linear hypergraph $H_{\mathrm{unif}}$ on a vertex set $W \supseteq V$
(embedding `emb`) and an injective assignment $i \mapsto \mathrm{tr}(i) \in H_{\mathrm{unif}}$
with $\mathrm{tr}(i) \cap V = E_i$ such that
(4.4.1) every other edge of $H_{\mathrm{unif}}$ meets $V$ in at most one vertex (so
$H \subseteq H_{\mathrm{unif}}|_{V}$ and $H_{\mathrm{unif}}|_{V} \setminus H$ consists of
singletons); (4.4.2) $D - C \le d_{H_{\mathrm{unif}}}(w) \le D$ for every $w$, and
$d_{H_{\mathrm{unif}}}(v) = d_H(v)$ for $v \in V$ with $d_H(v) \ge D - C$; (4.4.3)
$v(H_{\mathrm{unif}}) \le r (r-1)^2 D^3 N$. The paper allows any multi-hypergraph; nonempty
edges are assumed here. (Hierarchy $0 < 1/N_0, 1/D_0, 1/C_0 \ll 1/r \le 1/3$.) -/
def Lemma44Statement : Prop :=
  ∀ r : ℕ, 3 ≤ r → ∀ᶠ p : ℕ × ℝ × ℝ in atTop ×ˢ atTop ×ˢ atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = p.1 →
  ∀ (ι : Type) [DecidableEq ι] (E : ι → Finset V) (s : Finset ι), IsLinearFam E s →
    (∀ i ∈ s, (E i).Nonempty ∧ (E i).card ≤ r) → (∀ v, (mdegree E s v : ℝ) ≤ p.2.2) →
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (emb : V ↪ W) (Hu : Finset (Finset W))
    (tr : ι → Finset W),
    IsLinear Hu ∧ (∀ e ∈ Hu, e.card = r) ∧
    Set.InjOn tr s ∧ (∀ i ∈ s, tr i ∈ Hu ∧ ∀ v, v ∈ E i ↔ emb v ∈ tr i) ∧
    (∀ e ∈ Hu, (∃ i ∈ s, tr i = e) ∨ (univ.filter fun v => emb v ∈ e).card ≤ 1) ∧
    (∀ w, p.2.2 - p.2.1 ≤ (degree Hu w : ℝ) ∧ (degree Hu w : ℝ) ≤ p.2.2) ∧
    (∀ v, p.2.2 - p.2.1 ≤ (mdegree E s v : ℝ) → degree Hu (emb v) = mdegree E s v) ∧
    (Fintype.card W : ℝ) ≤ r * (r - 1) ^ 2 * p.2.2 ^ 3 * p.1

/-- **Lemma 4.4, exact-degree variant (not the paper's statement).** Let $r \ge 2$ and
$D \ge 1$ be integers. Every linear multi-hypergraph $H$ on $N$ vertices with nonempty edges
of at most $r$ vertices and $\Delta(H) \le D$ embeds, as in `Lemma44Statement`, into an
$r$-uniform linear hypergraph $H_{\mathrm{unif}}$ in which every vertex has degree exactly
$D$, with $v(H_{\mathrm{unif}}) \le 4 r^2 D^2 (N + r N D)$. This variant does not imply the
paper's Lemma 4.4 (its "moreover" clause and size bound differ) nor conversely; either
suffices for Lemma 8.1. -/
def Lemma44ExactStatement : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∀ D : ℕ, 1 ≤ D →
  ∀ (V : Type) [Fintype V] [DecidableEq V] (ι : Type) [DecidableEq ι] (E : ι → Finset V)
    (s : Finset ι), IsLinearFam E s → (∀ i ∈ s, 1 ≤ (E i).card ∧ (E i).card ≤ r) →
    (∀ v, mdegree E s v ≤ D) →
  ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (emb : V ↪ W) (Hu : Finset (Finset W))
    (tr : ι → Finset W),
    IsLinear Hu ∧ (∀ e ∈ Hu, e.card = r) ∧ (∀ w, degree Hu w = D) ∧ Set.InjOn tr s ∧
    (∀ i ∈ s, tr i ∈ Hu ∧ ∀ v, v ∈ E i ↔ emb v ∈ tr i) ∧
    (∀ e ∈ Hu, (∃ i ∈ s, tr i = e) ∨ (univ.filter fun v => emb v ∈ e).card ≤ 1) ∧
    (Fintype.card W : ℝ) ≤ 4 * r ^ 2 * D ^ 2 * (Fintype.card V + r * Fintype.card V * D)

/-- **Theorem 4.5 (Vizing).** Every graph $G$ with $\Delta(G) \le D$ satisfies
$\chi'(G) \le D + 1$; if moreover $D > 0$ and $G$ has at most two vertices of degree $D$,
then $\chi'(G) \le D$. -/
def Thm45Statement : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : Finset (Finset V)), (∀ e ∈ G, e.card = 2) →
  ∀ D : ℕ, (∀ v, degree G v ≤ D) →
    EdgeColorable G (D + 1) ∧ (0 < D → (univ.filter fun v => degree G v = D).card ≤ 2 →
      EdgeColorable G D)

/-- **Theorem 4.6 (Kahn).** Let $\alpha \in (0, 1)$ and $r \ge 2$. For every sufficiently
large integer $D$: if $H$ is a linear hypergraph with $\Delta(H) \le D$ and edges of at most
$r$ vertices, $C$ is a set of colours with $|C| \ge (1 + \alpha) D$, and $C(e) \subseteq C$
with $|C(e)| \le \alpha D / 2$ for each edge $e$, then $H$ has a proper edge colouring
$\varphi$ into $C$ with $\varphi(e) \notin C(e)$ for every edge. $D$ is taken to be an
integer. (Hierarchy $0 < 1/D_0 \ll \alpha, 1/r < 1$.) -/
def Thm46Statement : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ, 2 ≤ r → ∀ᶠ D : ℕ in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V] (H : Finset (Finset V)), IsLinear H →
    (∀ v, degree H v ≤ D) → (∀ e ∈ H, e.card ≤ r) →
  ∀ (C : Type) [Fintype C] [DecidableEq C], (1 + α) * D ≤ (Fintype.card C : ℝ) →
  ∀ forb : Finset V → Finset C, (∀ e ∈ H, ((forb e).card : ℝ) ≤ α * D / 2) →
  ∃ φ : Finset V → C, IsProperEdgeColoring H φ ∧ ∀ e ∈ H, φ e ∉ forb e

/-- **Theorem 4.6′ (Kahn's theorem for $D \ge \sqrt n$; a weakening of Theorem 4.6).** As
`Thm46Statement`, but for hypergraphs on $n$ vertices with $n$ sufficiently large and
$D \ge \sqrt n$, instead of $D$ sufficiently large. This is the only case used in the proof
(Proposition 6.10 and Lemma 8.3); `thm46w_of_thm46` derives it from Theorem 4.6. -/
def Thm46wStatement : Prop :=
  ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ r : ℕ, 2 ≤ r → ∀ᶠ n in atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = n →
  ∀ (H : Finset (Finset V)) (D : ℕ), IsLinear H → (∀ e ∈ H, e.card ≤ r) →
    (n : ℝ) ^ (1 / 2 : ℝ) ≤ D → (∀ v, degree H v ≤ D) →
  ∀ (C : Type) [Fintype C] [DecidableEq C], (1 + α) * D ≤ (Fintype.card C : ℝ) →
  ∀ forb : Finset V → Finset C, (∀ e ∈ H, ((forb e).card : ℝ) ≤ α * D / 2) →
  ∃ φ : Finset V → C, IsProperEdgeColoring H φ ∧ ∀ e ∈ H, φ e ∉ forb e

/-- **Theorem 4.6 implies Theorem 4.6′.** -/
theorem thm46w_of_thm46 (h : Thm46Statement) : Thm46wStatement := by
  intro α hα r hr
  obtain ⟨D₀, hD₀⟩ := eventually_atTop.1 (h α hα r hr)
  filter_upwards [eventually_ge_atTop (D₀ ^ 2)] with n hn V _ _ _ H D hlin hr' hD hdeg
    C _ _ hC forb hforb
  have h1 : (D₀ : ℝ) ≤ (n : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, ← Real.sqrt_sq (Nat.cast_nonneg D₀)]
    exact Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have h2 : D₀ ≤ D := by exact_mod_cast h1.trans hD
  exact hD₀ D h2 V H hlin hdeg hr' C hC forb hforb

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
