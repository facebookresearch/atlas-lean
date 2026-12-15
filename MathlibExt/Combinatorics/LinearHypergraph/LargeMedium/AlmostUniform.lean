/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Reordering.Neighbourhood
import MathlibExt.Combinatorics.LinearHypergraph.Counting
import Mathlib.Data.Nat.Choose.Cast

/-!
# Colouring edges of almost equal sizes (Corollary 6.5)

Corollary 6.5 of D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), 537–618 (arXiv:2101.04698): if all
edges of a linear hypergraph $H$ on $n$ vertices have sizes in $[r, (1 + \alpha) r]$ with
$r \le (1 - \zeta)\sqrt n$, then the line graph of $H$ is locally sparse and Theorem 6.4
(Molloy–Reed) gives $\chi'(H) \le (1 - \zeta/500) n$.

The paper's constant $1/500$ comes from the constant $e^{-6}$ of Theorem 6.4. We derive the
corollary from Theorem 6.4 with any constants $c \in (0, 1]$ and $k$
(`Thm64ConstStatement c k`); the bound becomes $\chi'(H) \le (1 - c (5/6)^k \zeta^k/2) n$. This
is the statement `Cor65ConstStatement`.

## Main definitions

* `hyperLineGraph`: the line graph of a finite hypergraph, on the type of its edges.
* `Cor65ConstStatement`: Corollary 6.5 with the bound $(1 - c' \zeta^k) n$.

## Main results

* `cor_6_5_const`: `Thm64ConstStatement c k → Cor65ConstStatement (c * (5/6)^k / 2) k` for
  $0 < c \le 1$.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz

open Finset Filter Topology

variable {V : Type*} [DecidableEq V]

-- Line graph of a hypergraph: the simple graph on the edges of $H$ in which two distinct
-- edges are adjacent when they intersect.
def hyperLineGraph (H : Finset (Finset V)) : SimpleGraph {e // e ∈ H} where
  Adj a b := a ≠ b ∧ (a.1 ∩ b.1).Nonempty
  symm := ⟨fun a b h => ⟨h.1.symm, by rw [inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun a h => h.1 rfl⟩

instance (H : Finset (Finset V)) : DecidableRel (hyperLineGraph H).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (a.1 ∩ b.1).Nonempty))

/-- **Corollary 6.5 with constants $c$ and $k$.** For real $c$ and $k \in \mathbb N$: for every
$\zeta \in (0, 1)$, every sufficiently small $\alpha > 0$, and all pairs $(n, r)$ of sufficiently
large integers with $r \le (1 - \zeta)\sqrt n$, every linear hypergraph $H$ on $n$ vertices (any
two distinct edges share at most one vertex) all of whose edges have between $r$ and
$(1 + \alpha) r$ vertices has a proper edge colouring (distinct intersecting edges get distinct
colours) with colours in $\{0, \dots, m - 1\}$, where $m = \lfloor (1 - c\zeta^k) n \rfloor$.
The paper states the case $c = 1/500$, $k = 1$, in the form $\chi'(H) \le (1 - \zeta/500) n$.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Corollary 6.5. -/
def Cor65ConstStatement (c : ℝ) (k : ℕ) : Prop :=
  ∀ ζ ∈ Set.Ioo (0 : ℝ) 1, ∀ᶠ α in 𝓝[>] (0 : ℝ), ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
  ∀ (V : Type) [Fintype V] [DecidableEq V], Fintype.card V = p.1 →
    (p.2 : ℝ) ≤ (1 - ζ) * Real.sqrt p.1 → ∀ H : Finset (Finset V), IsLinear H →
    (∀ e ∈ H, p.2 ≤ e.card ∧ (e.card : ℝ) ≤ (1 + α) * p.2) →
    EdgeColorable H ⌊(1 - c * ζ ^ k) * p.1⌋₊

/-- Neighbours in the line graph are neighbours in the hypergraph. -/
private theorem card_neighborFinset_hyperLineGraph_le {H : Finset (Finset V)} (a : {e // e ∈ H}) :
    #((hyperLineGraph H).neighborFinset a) ≤ #(nbrs H a.1) := by
  refine card_le_card_of_injOn Subtype.val (fun b hb => ?_) Subtype.val_injective.injOn
  rw [mem_coe, SimpleGraph.mem_neighborFinset] at hb
  rw [mem_coe, mem_nbrs]
  refine ⟨b.2, fun h => hb.1 (Subtype.ext h.symm), ?_⟩
  rw [inter_comm]
  exact hb.2

/-- Common neighbours in the line graph are common neighbours in the hypergraph. -/
private theorem card_neighborFinset_inter_hyperLineGraph_le {H : Finset (Finset V)}
    (a b : {e // e ∈ H}) :
    #((hyperLineGraph H).neighborFinset a ∩ (hyperLineGraph H).neighborFinset b) ≤
      #(nbrs H a.1 ∩ nbrs H b.1) := by
  refine card_le_card_of_injOn Subtype.val (fun g hg => ?_) Subtype.val_injective.injOn
  rw [mem_coe, mem_inter, SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset] at hg
  rw [mem_coe, mem_inter, mem_nbrs, mem_nbrs]
  refine ⟨⟨g.2, fun h => hg.1.1 (Subtype.ext h.symm), ?_⟩,
    ⟨g.2, fun h => hg.2.1 (Subtype.ext h.symm), ?_⟩⟩
  · rw [inter_comm]
    exact hg.1.2
  · rw [inter_comm]
    exact hg.2.2

/-- **Edges inside a neighbourhood.** In a finite simple graph, if every vertex of $N(v)$ has at
most $D$ neighbours in $N(v)$, then $N(v)$ spans at most $|N(v)| D/2$ edges. -/
private theorem two_mul_card_edges_nbhd_le {W : Type*} [Fintype W] [DecidableEq W]
    (G : SimpleGraph W) [DecidableRel G.Adj] (v : W) {D : ℝ}
    (hD : ∀ u ∈ G.neighborFinset v, (#(G.neighborFinset v ∩ G.neighborFinset u) : ℝ) ≤ D) :
    (#((G.neighborFinset v).sym2.filter fun z => z ∈ G.edgeFinset) : ℝ) * 2 ≤
      #(G.neighborFinset v) * D := by
  have h := card_nsmul_le_card_nsmul (s := (G.neighborFinset v).sym2.filter
    fun z => z ∈ G.edgeFinset) (t := G.neighborFinset v) (r := fun z u => u ∈ z)
    (m := (2 : ℝ)) (n := D) ?_ ?_
  · simpa [nsmul_eq_mul] using h
  · intro z hz
    rw [mem_filter] at hz
    obtain ⟨hzs, hze⟩ := hz
    induction z using Sym2.ind with
    | h a b =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet] at hze
      rw [mk_mem_sym2_iff] at hzs
      have hab := G.ne_of_adj hze
      have hsub : ({a, b} : Finset W) ⊆ (G.neighborFinset v).bipartiteAbove (fun z u => u ∈ z)
          s(a, b) := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rw [mem_bipartiteAbove]
        rcases hx with rfl | rfl
        · exact ⟨hzs.1, Sym2.mem_mk_left _ _⟩
        · exact ⟨hzs.2, Sym2.mem_mk_right _ _⟩
      have := card_le_card hsub
      rw [card_pair hab] at this
      exact_mod_cast this
  · intro u hu
    refine le_trans ?_ (hD u hu)
    refine Nat.cast_le.2 (card_le_card_of_forall_subsingleton (fun z w => z = s(u, w)) ?_ ?_)
    · intro z hz
      rw [mem_bipartiteBelow, mem_filter] at hz
      obtain ⟨⟨hzs, hze⟩, huz⟩ := hz
      refine ⟨Sym2.Mem.other huz, mem_inter.2 ⟨mem_sym2_iff.1 hzs _ (Sym2.other_mem huz), ?_⟩,
        (Sym2.other_spec huz).symm⟩
      rw [SimpleGraph.mem_neighborFinset, ← SimpleGraph.mem_edgeSet, Sym2.other_spec huz,
        ← SimpleGraph.mem_edgeFinset]
      exact hze
    · intro w _ z hz z' hz'
      exact hz.2.trans hz'.2.symm

/-- The arithmetic of Corollary 6.5: the line graph is locally sparse. -/
private lemma cor65_sparse_real {n r α ζ Δ Dr : ℝ} (hζ0 : 0 < ζ) (hζ1 : ζ < 1) (hα0 : 0 ≤ α)
    (hα : α ≤ ζ / 12) (hr : 1 / (r - 1) ≤ ζ / 24) (hr1 : 0 < r - 1) (hn : 48 / ζ ≤ n)
    (hrn : r ≤ (1 - ζ) * Real.sqrt n) (hΔ : (1 + α) * n - 1 ≤ Δ)
    (hDr : Dr ≤ n / (r - 1) + ((1 + α) * r) ^ 2) :
    Dr ≤ (1 - 5 * ζ / 6) * (Δ - 1) := by
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have hr0 : 0 ≤ r := by linarith
  have hr2 : r ^ 2 ≤ (1 - ζ) ^ 2 * n := by
    have h1 : r ^ 2 ≤ ((1 - ζ) * Real.sqrt n) ^ 2 := pow_le_pow_left₀ hr0 hrn 2
    rwa [mul_pow, Real.sq_sqrt hn0.le] at h1
  have hsq : (1 - ζ) ^ 2 ≤ 1 - ζ := by nlinarith
  have hb : ((1 + α) * r) ^ 2 ≤ (1 + α) ^ 2 * (1 - ζ) * n := by
    rw [mul_pow]
    have := mul_le_mul_of_nonneg_left hr2 (sq_nonneg (1 + α))
    nlinarith [mul_le_mul_of_nonneg_left hsq (mul_nonneg (sq_nonneg (1 + α)) hn0.le)]
  have hc : (1 + α) * (1 - ζ) ≤ 1 - 11 * ζ / 12 := by nlinarith
  have hb2 : (1 + α) ^ 2 * (1 - ζ) * n ≤ (1 + α) * (1 - 11 * ζ / 12) * n := by
    have : (1 + α) ^ 2 * (1 - ζ) = (1 + α) * ((1 + α) * (1 - ζ)) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc (by linarith)) hn0.le
  have hnr : n / (r - 1) ≤ ζ / 24 * n := by
    rw [div_eq_mul_one_div, mul_comm]
    exact mul_le_mul_of_nonneg_right hr hn0.le
  have h2 : 2 ≤ ζ / 24 * n := by
    rw [div_le_iff₀ hζ0] at hn
    linarith
  have hΔ' : (1 - 5 * ζ / 6) * ((1 + α) * n - 2) ≤ (1 - 5 * ζ / 6) * (Δ - 1) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  nlinarith

/-- The degree bound of Corollary 6.5: an edge has at most $(1 + \alpha) r (n - r)/(r - 1)$
neighbours. -/
private lemma cor65_card_nbrs_le [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H) {r : ℕ}
    {α : ℝ} (hr : 2 ≤ r) (hsize : ∀ e ∈ H, r ≤ e.card ∧ (e.card : ℝ) ≤ (1 + α) * r)
    {a : Finset V} (ha : a ∈ H) :
    (#(nbrs H a) : ℝ) ≤ (1 + α) * r * (Fintype.card V - r) / (r - 1) := by
  have hr1 : (0 : ℝ) < r - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  have hsum := hH.sum_card_sub_one_le_of_subset_nbrs ha (subset_refl _)
  have hlow : #(nbrs H a) * (r - 1) ≤ ∑ f ∈ nbrs H a, (#f - 1) :=
    calc #(nbrs H a) * (r - 1) = ∑ _f ∈ nbrs H a, (r - 1) := by rw [sum_const, smul_eq_mul]
      _ ≤ _ := sum_le_sum fun f hf => Nat.sub_le_sub_right (hsize f (mem_nbrs.1 hf).1).1 1
  have hcomb := hlow.trans hsum
  have haN : #a ≤ Fintype.card V := card_le_univ a
  have hcR : (#(nbrs H a) : ℝ) * (r - 1) ≤ #a * (Fintype.card V - #a) := by
    have := Nat.cast_le (α := ℝ) |>.2 hcomb
    rwa [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub haN,
      Nat.cast_one] at this
  have haR : (r : ℝ) ≤ #a := by exact_mod_cast (hsize a ha).1
  have haN' : (#a : ℝ) ≤ Fintype.card V := by exact_mod_cast haN
  have h2 : (#a : ℝ) * (Fintype.card V - #a) ≤ (1 + α) * r * (Fintype.card V - r) :=
    calc (#a : ℝ) * (Fintype.card V - #a) ≤ ((1 + α) * r) * (Fintype.card V - #a) :=
          mul_le_mul_of_nonneg_right (hsize a ha).2 (by linarith)
      _ ≤ (1 + α) * r * (Fintype.card V - r) := by
          apply mul_le_mul_of_nonneg_left (by linarith)
          have : (0 : ℝ) ≤ r := Nat.cast_nonneg _
          linarith [(hsize a ha).2]
  rw [le_div_iff₀ hr1]
  linarith

/-- The codegree bound of Corollary 6.5: two intersecting edges have at most
$n/(r - 1) + ((1 + \alpha) r)^2$ common neighbours. -/
private lemma cor65_card_nbrs_inter_le [Fintype V] {H : Finset (Finset V)} (hH : IsLinear H)
    {r : ℕ} {α : ℝ} (hr : 2 ≤ r) (hsize : ∀ e ∈ H, r ≤ e.card ∧ (e.card : ℝ) ≤ (1 + α) * r)
    {a b : Finset V} (ha : a ∈ H) (hb : b ∈ H) (hne : a ≠ b) (hint : (a ∩ b).Nonempty) :
    (#(nbrs H a ∩ nbrs H b) : ℝ) ≤ Fintype.card V / (r - 1) + ((1 + α) * r) ^ 2 := by
  have hr1 : (0 : ℝ) < r - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  obtain ⟨v, hv⟩ := hint
  have hvuniq : ∀ x ∈ a, x ∈ b → x = v := fun x hx hx' =>
    card_le_one.1 (hH a ha b hb hne) x (mem_inter.2 ⟨hx, hx'⟩) v hv
  have hsplit := card_filter_add_card_filter_not (s := nbrs H a ∩ nbrs H b) (fun g => v ∈ g)
  have h1 : #((nbrs H a ∩ nbrs H b).filter fun g => v ∈ g) ≤ degree H v := by
    unfold degree
    exact card_le_card fun g hg => by
      rw [mem_filter] at hg ⊢
      exact ⟨(mem_nbrs.1 (mem_inter.1 hg.1).1).1, hg.2⟩
  have hdegv := hH.degree_mul_le (v := v) (k := r) fun f hf _ => (hsize f hf).1
  have h2 : #((nbrs H a ∩ nbrs H b).filter fun g => ¬ v ∈ g) ≤ #a * #b :=
    hH.card_le_mul_of_subset_nbrs_inter (filter_subset _ _) fun g hg x hx w hw hxw => by
      rw [mem_filter] at hg
      rw [mem_inter] at hx hw
      subst hxw
      exact hg.2 (hvuniq x hx.2 hw.2 ▸ hx.1)
  have hN1 : 1 ≤ Fintype.card V :=
    le_trans (by omega) ((hsize a ha).1.trans (card_le_univ a))
  have hdegR : (degree H v : ℝ) ≤ Fintype.card V / (r - 1) := by
    have h := Nat.cast_le (α := ℝ) |>.2 hdegv
    rw [Nat.cast_mul, Nat.cast_sub (show 1 ≤ r by omega), Nat.cast_sub hN1, Nat.cast_one] at h
    rw [le_div_iff₀ hr1]
    linarith
  have hab2 : (#a : ℝ) * #b ≤ ((1 + α) * r) ^ 2 := by
    rw [sq]
    exact mul_le_mul (hsize a ha).2 (hsize b hb).2 (Nat.cast_nonneg _)
      (le_trans (Nat.cast_nonneg _) (hsize a ha).2)
  have hsplitR : (#(nbrs H a ∩ nbrs H b) : ℝ) =
      #((nbrs H a ∩ nbrs H b).filter fun g => v ∈ g) +
      #((nbrs H a ∩ nbrs H b).filter fun g => ¬ v ∈ g) := by
    exact_mod_cast hsplit.symm
  have h1R : (#((nbrs H a ∩ nbrs H b).filter fun g => v ∈ g) : ℝ) ≤ degree H v := by
    exact_mod_cast h1
  have h2R : (#((nbrs H a ∩ nbrs H b).filter fun g => ¬ v ∈ g) : ℝ) ≤ #a * #b := by
    exact_mod_cast h2
  linarith

/-- Bounds on $\Delta = \lfloor (1 + \alpha) r (n - r)/(r - 1) \rfloor$ in Corollary 6.5. -/
private lemma cor65_Delta_bounds {n r α : ℝ} (hr1 : 0 < r - 1) (hr2 : r ^ 2 ≤ n)
    (hα0 : 0 ≤ α) (hr0 : 0 ≤ r) (hrn : r ≤ n) :
    (1 + α) * n - 1 ≤ (⌊(1 + α) * r * (n - r) / (r - 1)⌋₊ : ℝ) ∧
      (⌊(1 + α) * r * (n - r) / (r - 1)⌋₊ : ℝ) ≤ (1 + α) * (1 + 1 / (r - 1)) * n := by
  constructor
  · have h1 : n ≤ r * (n - r) / (r - 1) := by
      rw [le_div_iff₀ hr1]
      nlinarith
    have h2 : (1 + α) * n ≤ (1 + α) * r * (n - r) / (r - 1) := by
      rw [mul_assoc, mul_div_assoc]
      exact mul_le_mul_of_nonneg_left h1 (by linarith)
    have := Nat.lt_floor_add_one ((1 + α) * r * (n - r) / (r - 1))
    linarith
  · have hnr : 0 ≤ n - r := by linarith
    refine (Nat.floor_le (div_nonneg (by positivity) hr1.le)).trans ?_
    rw [div_le_iff₀ hr1]
    have e : (1 + α) * (1 + 1 / (r - 1)) * n * (r - 1) = (1 + α) * r * n := by
      field_simp
      ring
    rw [e]
    have := mul_nonneg (mul_nonneg (show (0 : ℝ) ≤ 1 + α by linarith) hr0) hr0
    nlinarith

/-- The local sparsity bound of Corollary 6.5 from the codegree bound. -/
private lemma cor65_sparse_final {E N Δ Dr z : ℝ} (hE : E * 2 ≤ N * Dr) (hN : N ≤ Δ)
    (hDr0 : 0 ≤ Dr) (hΔ0 : 0 ≤ Δ) (hDr : Dr ≤ z * (Δ - 1)) : E ≤ z * (Δ * (Δ - 1) / 2) := by
  have h1 := mul_le_mul_of_nonneg_right hN hDr0
  have h2 := mul_le_mul_of_nonneg_left hDr hΔ0
  nlinarith

/-- The colour count of Corollary 6.5. -/
private lemma cor65_colours_real {n r α u Δ : ℝ} (hn : 0 ≤ n) (hr1 : 0 < r - 1)
    (hα1 : α ≤ 1) (hα : α ≤ u / 3) (hru : 1 / (r - 1) ≤ u / 3) (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2)
    (hΔ : Δ ≤ (1 + α) * (1 + 1 / (r - 1)) * n) : (1 - 2 * u) * Δ ≤ (1 - u) * n := by
  have hd0 : 0 ≤ 1 / (r - 1) := div_nonneg zero_le_one hr1.le
  have hαd : α * (1 / (r - 1)) ≤ u / 3 := le_trans (mul_le_of_le_one_left hd0 hα1) hru
  have hfac : (1 + α) * (1 + 1 / (r - 1)) ≤ 1 + u := by nlinarith
  have h1 : Δ ≤ (1 + u) * n := hΔ.trans (mul_le_mul_of_nonneg_right hfac hn)
  have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 - 2 * u by linarith)
  nlinarith [mul_nonneg (mul_nonneg hu0 hu0) hn]

/-- **Corollary 6.5 from Theorem 6.4 with constants $c$ and $k$.** Let $0 < c \le 1$ and
$k \in \mathbb N$. Assume Theorem 6.4 of Molloy and Reed in the following form: for every
$\zeta \in (0, 1]$ and every sufficiently large integer $\Delta$, every finite simple graph $G$
with maximum degree at most $\Delta$ in which the neighbourhood of every vertex spans at most
$(1 - \zeta)\binom{\Delta}{2}$ edges has a proper vertex colouring with
$\lfloor (1 - c\zeta^k)\Delta \rfloor$ colours. Then for every $\zeta \in (0, 1)$, every
sufficiently small $\alpha > 0$, and all pairs $(n, r)$ of sufficiently large integers with
$r \le (1 - \zeta)\sqrt n$, every linear hypergraph $H$ on $n$ vertices (any two distinct edges
share at most one vertex) all of whose edges have between $r$ and $(1 + \alpha) r$ vertices has
a proper edge colouring (distinct intersecting edges get distinct colours) with
$\lfloor (1 - c'\zeta^k) n \rfloor$ colours, where $c' = c (5/6)^k/2$.

The paper uses Theorem 6.4 with $c = e^{-6}$, $k = 1$ and obtains the constant $c' = 1/500$;
the constant $c (5/6)^k/2$ is derived here.

Source: D. Y. Kang, T. Kelly, D. Kühn, A. Methuku and D. Osthus, *A proof of the
Erdős–Faber–Lovász conjecture*, Ann. of Math. 198 (2023), Corollary 6.5. -/
theorem cor_6_5_const {c : ℝ} {k : ℕ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (h64 : Thm64ConstStatement c k) : Cor65ConstStatement (c * (5 / 6) ^ k / 2) k := by
  intro ζ hζ
  obtain ⟨hζ0, hζ1⟩ := hζ
  have hu0 : 0 < c * (5 / 6) ^ k / 2 * ζ ^ k := by positivity
  have hu1 : c * (5 / 6) ^ k / 2 * ζ ^ k ≤ 1 / 2 := by
    have h1 : (5 / 6 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h2 : ζ ^ k ≤ 1 := pow_le_one₀ hζ0.le hζ1.le
    have h3 : c * (5 / 6) ^ k * ζ ^ k ≤ 1 * 1 * 1 :=
      mul_le_mul (mul_le_mul hc1 h1 (by positivity) zero_le_one) h2 (by positivity)
        (by norm_num)
    have e : c * (5 / 6) ^ k / 2 * ζ ^ k = c * (5 / 6) ^ k * ζ ^ k / 2 := by ring
    rw [e]
    linarith
  set u := c * (5 / 6) ^ k / 2 * ζ ^ k with hu_def
  have hcz : c * (5 * ζ / 6) ^ k = 2 * u := by
    rw [hu_def]
    simp only [div_pow, mul_pow]
    ring
  obtain ⟨Δ₀, hΔ₀⟩ := eventually_atTop.1 (h64 (5 * ζ / 6) (by positivity) (by linarith))
  have hA : 0 < min (ζ / 12) (min (u / 3) 1) :=
    lt_min (by positivity) (lt_min (by positivity) one_pos)
  filter_upwards [Ioo_mem_nhdsGT hA] with α hα
  obtain ⟨hα0, hαA⟩ := hα
  have hα1 : α ≤ ζ / 12 := hαA.le.trans (min_le_left _ _)
  have hα2 : α ≤ u / 3 := hαA.le.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hα3 : α ≤ 1 := hαA.le.trans ((min_le_right _ _).trans (min_le_right _ _))
  have hev : ∀ᶠ p : ℕ × ℕ in atTop ×ˢ atTop,
      ⌈48 / ζ⌉₊ + Δ₀ + 2 ≤ p.1 ∧ ⌈24 / ζ + 3 / u⌉₊ + 2 ≤ p.2 :=
    (tendsto_fst.eventually (eventually_ge_atTop _)).and
      (tendsto_snd.eventually (eventually_ge_atTop _))
  filter_upwards [hev] with p hp V _ _ hV hrn H hH hsize
  obtain ⟨hp1, hp2⟩ := hp
  obtain ⟨n, r⟩ := p
  simp only at hp1 hp2 hV hrn hsize ⊢
  subst hV
  have hr2N : 2 ≤ r := by omega
  have hnR : (48 / ζ : ℝ) ≤ Fintype.card V :=
    (Nat.le_ceil _).trans (by exact_mod_cast (show ⌈48 / ζ⌉₊ ≤ Fintype.card V by omega))
  have hrR : (24 / ζ + 3 / u : ℝ) ≤ r - 2 := by
    have h1 := (Nat.le_ceil (24 / ζ + 3 / u)).trans
      (show ((⌈24 / ζ + 3 / u⌉₊ : ℕ) : ℝ) ≤ ((r - 2 : ℕ) : ℝ) by
        exact_mod_cast (show ⌈24 / ζ + 3 / u⌉₊ ≤ r - 2 by omega))
    rwa [Nat.cast_sub hr2N, Nat.cast_ofNat] at h1
  have h24 : (0 : ℝ) ≤ 24 / ζ := by positivity
  have h3u : (0 : ℝ) ≤ 3 / u := by positivity
  have hr1 : (0 : ℝ) < r - 1 := by linarith
  have hrζ : 1 / ((r : ℝ) - 1) ≤ ζ / 24 := by
    rw [div_le_iff₀ hr1]
    have : 24 / ζ ≤ (r : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hζ0] at this
    linarith
  have hru : 1 / ((r : ℝ) - 1) ≤ u / 3 := by
    rw [div_le_iff₀ hr1]
    have : 3 / u ≤ (r : ℝ) - 1 := by linarith
    rw [div_le_iff₀ hu0] at this
    linarith
  have hn0 : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hnR
  have hr0 : (0 : ℝ) ≤ r := Nat.cast_nonneg _
  have hr2 : (r : ℝ) ^ 2 ≤ Fintype.card V := by
    have h1 : (r : ℝ) ^ 2 ≤ ((1 - ζ) * Real.sqrt (Fintype.card V)) ^ 2 :=
      pow_le_pow_left₀ hr0 hrn 2
    rw [mul_pow, Real.sq_sqrt hn0.le] at h1
    have : (1 - ζ) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hrn' : (r : ℝ) ≤ Fintype.card V := by nlinarith
  obtain ⟨hΔlow, hΔhigh⟩ := cor65_Delta_bounds hr1 hr2 hα0.le hr0 hrn'
  set Δ := ⌊(1 + α) * r * (Fintype.card V - r) / (r - 1)⌋₊ with hΔ_def
  -- the line graph
  have hmax : (hyperLineGraph H).maxDegree ≤ Δ := by
    refine SimpleGraph.maxDegree_le_of_forall_degree_le _ _ fun a => ?_
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Nat.le_floor ((Nat.cast_le.2 (card_neighborFinset_hyperLineGraph_le a)).trans
      (cor65_card_nbrs_le hH hr2N hsize a.2))
  have hsparse : ∀ a, ((((hyperLineGraph H).neighborFinset a).sym2.filter
      fun z => z ∈ (hyperLineGraph H).edgeFinset).card : ℝ) ≤
      (1 - 5 * ζ / 6) * (Δ.choose 2 : ℕ) := by
    intro a
    have hcommon : ∀ b ∈ (hyperLineGraph H).neighborFinset a,
        (#((hyperLineGraph H).neighborFinset a ∩ (hyperLineGraph H).neighborFinset b) : ℝ) ≤
          Fintype.card V / (r - 1) + ((1 + α) * r) ^ 2 := by
      intro b hb
      rw [SimpleGraph.mem_neighborFinset] at hb
      exact (Nat.cast_le.2 (card_neighborFinset_inter_hyperLineGraph_le a b)).trans
        (cor65_card_nbrs_inter_le hH hr2N hsize a.2 b.2 (fun h => hb.1 (Subtype.ext h)) hb.2)
    have h2E := two_mul_card_edges_nbhd_le (hyperLineGraph H) a hcommon
    have hdegA : (#((hyperLineGraph H).neighborFinset a) : ℝ) ≤ Δ := by
      rw [SimpleGraph.card_neighborFinset_eq_degree]
      exact_mod_cast ((hyperLineGraph H).degree_le_maxDegree a).trans hmax
    have hDr0 : (0 : ℝ) ≤ Fintype.card V / (r - 1) + ((1 + α) * r) ^ 2 := by
      have : (0 : ℝ) ≤ Fintype.card V / (r - 1) := div_nonneg hn0.le hr1.le
      positivity
    have hDrb := cor65_sparse_real hζ0 hζ1 hα0.le hα1 hrζ hr1 hnR hrn hΔlow le_rfl
    rw [Nat.cast_choose_two]
    exact cor65_sparse_final h2E hdegA hDr0 (Nat.cast_nonneg _) hDrb
  -- Theorem 6.4
  have hΔbig : Δ₀ ≤ Δ := by
    have h1 : ((⌈48 / ζ⌉₊ + Δ₀ + 2 : ℕ) : ℝ) ≤ Fintype.card V := by exact_mod_cast hp1
    push_cast at h1
    have h2 : (0 : ℝ) ≤ ⌈48 / ζ⌉₊ := Nat.cast_nonneg _
    have : (Δ₀ : ℝ) ≤ Δ := by nlinarith
    exact_mod_cast this
  obtain ⟨C⟩ := hΔ₀ Δ hΔbig {e // e ∈ H} (hyperLineGraph H) hmax hsparse
  have hle : ⌊(1 - c * (5 * ζ / 6) ^ k) * Δ⌋₊ ≤ ⌊(1 - u) * Fintype.card V⌋₊ := by
    apply Nat.floor_le_floor
    rw [hcz]
    exact cor65_colours_real hn0.le hr1 hα3 hα2 hru hu0.le hu1 hΔhigh
  have hpos : 0 < ⌊(1 - u) * Fintype.card V⌋₊ := by
    apply Nat.floor_pos.2
    have : (2 : ℝ) ≤ Fintype.card V := by
      have := hnR
      rw [div_le_iff₀ hζ0] at this
      nlinarith
    nlinarith
  refine ⟨fun e => if h : e ∈ H then Fin.castLE hle (C ⟨e, h⟩) else ⟨0, hpos⟩, ?_⟩
  intro e he f hf hne hint heq
  simp only [he, hf, ↓reduceDIte] at heq
  exact C.valid (show (hyperLineGraph H).Adj ⟨e, he⟩ ⟨f, hf⟩ from
    ⟨fun h => hne (congrArg Subtype.val h), hint⟩) (Fin.castLE_injective hle heq)

end MathlibExt.Combinatorics.LinearHypergraph.ErdosFaberLovasz
