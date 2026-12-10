/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
# Incubators

Incubators are the undirected graphs of Goldberg, Lapinskas, Lengler, Meier, Panagiotou and
Pfister on which the Moran process with mutant fitness `r > 1` goes extinct with probability as
small as the lower bounds of `Domains.Biology.Ecology.MoranAmplifierBounds` allow. An incubator
with parameter `k` has `k` stars, whose centres form `V₂` and whose leaves form `V₁`, joined
to a set `V₃` of `β k` vertices that induces a small-set expander, where `β = 26 ⌈r² / (r - 1)⌉`.
The branching factor `b` sets the edge density.

## Main definitions

* `IsSmallSetExpanderOn G U d`: the induced graph `G[U]` is a small-set expander of degree `d`.
* `IsIncubator r b G k`: `G` is an incubator with branching factor `b` and parameter `k`.

## Main results

* `card_edgeFinset_div_card_bounds`: the numbers of vertices and edges of an incubator.
* `isIncubator_denseGraph_and_connected`: for `b(k) = ⌊√k⌋` and `k` a perfect square, a dense
  incubator exists for every such `k ≥ 1`, and every one is connected.

## Implementation notes

* The parts `V₁`, `V₂`, `V₃` are finite sets of vertices of `G` that partition its vertex type,
  and the edges of `G[S, T]` are counted from `S` as `∑_{v ∈ S} |N(v) ∩ T|`.
* When `b(k)² = k`, the degree `β k - 1` of `G[V₃]` forces it to be a clique, and the
  edge count `β k b(k)² = |V₂| |V₃|` forces `G[V₂, V₃]` to be complete bipartite. Every vertex then
  reaches `V₃`, which gives connectedness.
* The upper bounds on the extinction probability of incubators, Theorems 2 and 6 of the source,
  are stated in `WantedExt.Biology.Ecology.IncubatorAmplifierWanted`.
* Undocumented public parts, used by the documented statements: the constant `incubatorConst`
  (`β`), the predicate `IsBiregular`, and the dense incubator `denseGraph` with its adjacency
  `denseAdj`.

## References

* L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
  *Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758
  (2019) 73–93, arXiv:1611.04209v4, Definitions 4 and 5, Observation 8 and Theorem 2.
-/

@[expose] public section

namespace Domains.Biology.Ecology.MoranIncubators

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

-- The constant `β = 26 ⌈r² / (r - 1)⌉` of the incubators.
noncomputable def incubatorConst (r : ℝ) : ℕ := 26 * ⌈r ^ 2 / (r - 1)⌉₊

-- The bipartite graph `G[S, T]` is biregular with `e` edges: all vertices of `S` have the same
-- number of neighbours in `T`, all vertices of `T` the same number of neighbours in `S`, and
-- there are `e` edges between `S` and `T`.
def IsBiregular (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) (e : ℕ) : Prop :=
  (∃ a, ∀ v ∈ S, (G.neighborFinset v ∩ T).card = a) ∧
    (∃ a, ∀ w ∈ T, (G.neighborFinset w ∩ S).card = a) ∧
      ∑ v ∈ S, (G.neighborFinset v ∩ T).card = e

/-- **Small-set expander on a vertex set.** For a finite simple graph $G$, a set $U$ of $u$ vertices
and a natural number $d$, the induced graph $G[U]$ is a small-set expander of degree $d$ when every
vertex of $U$ has exactly $d$ neighbours in $U$, and every nonempty $S \subseteq U$ with
$|S| \le u^{1/3}$ has at least $d |S| / 4$ edges of $G[U]$ from $S$ to $U \setminus S$, counted as
$\sum_{v \in S} |N(v) \cap (U \setminus S)|$.

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), Definition 4, which is stated there for
a $d$-regular graph; the form for an induced graph $G[U]$ is introduced here, for its use on
$G[V_3]$ in Definition 5. -/
def IsSmallSetExpanderOn (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (d : ℕ) :
    Prop :=
  (∀ v ∈ U, (G.neighborFinset v ∩ U).card = d) ∧
    ∀ S ⊆ U, S.Nonempty → (S.card : ℝ) ≤ (U.card : ℝ) ^ ((1 : ℝ) / 3) →
      (d : ℝ) / 4 * S.card ≤ ∑ v ∈ S, ((G.neighborFinset v ∩ (U \ S)).card : ℝ)

/-- **Incubator with branching factor $b$.** For a real number $r$, let
$\beta = 26 \lceil r^2 / (r - 1) \rceil$, with the ceiling of a negative number read as $0$ and
$x/0$ read as $0$, so that $\beta = 0$ when $r \le 1$. Let $b$ be a function from the natural
numbers to the natural numbers, and $k \ge 1$ with $b(k) \ge 1$. A finite simple graph $G$ is an
incubator with branching factor $b$ and parameter $k$ when its vertex set is the disjoint union of
sets $V_1$, $V_2$, $V_3$ such that
1. $|V_1| = k \lceil r \sqrt{\beta}\, b(k) \rceil$, $|V_2| = k$ and $|V_3| = \beta k$;
2. $G[V_1, V_2]$ is biregular with $k \lceil r \sqrt{\beta}\, b(k) \rceil$ edges;
3. $G[V_2, V_3]$ is biregular with $\beta k\, b(k)^2$ edges;
4. $G[V_1]$, $G[V_2]$ and $G[V_1, V_3]$ have no edges;
5. $G[V_3]$ is a small-set expander of degree $\beta b(k)^2 - 1$ (`IsSmallSetExpanderOn`).
Here a bipartite graph $G[S, T]$ is biregular with $e$ edges when all vertices of $S$ have the same
number of neighbours in $T$, all vertices of $T$ the same number of neighbours in $S$, and $e$
edges join $S$ and $T$.

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), Definition 5, which defines the family
for $r > 1$ and functions $b$ from the positive integers to the positive integers with
$b(k) \le \sqrt{k}$. -/
def IsIncubator (r : ℝ) (b : ℕ → ℕ) (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  1 ≤ k ∧ 1 ≤ b k ∧ ∃ V₁ V₂ V₃ : Finset V, Disjoint V₁ V₂ ∧ Disjoint V₁ V₃ ∧ Disjoint V₂ V₃ ∧
    V₁ ∪ V₂ ∪ V₃ = univ ∧
    V₁.card = k * ⌈r * Real.sqrt (incubatorConst r) * b k⌉₊ ∧ V₂.card = k ∧
    V₃.card = incubatorConst r * k ∧
    IsBiregular G V₁ V₂ (k * ⌈r * Real.sqrt (incubatorConst r) * b k⌉₊) ∧
    IsBiregular G V₂ V₃ (incubatorConst r * k * b k ^ 2) ∧
    (∀ u ∈ V₁, ∀ v ∈ V₁, ¬ G.Adj u v) ∧ (∀ u ∈ V₂, ∀ v ∈ V₂, ¬ G.Adj u v) ∧
    (∀ u ∈ V₁, ∀ v ∈ V₃, ¬ G.Adj u v) ∧
    IsSmallSetExpanderOn G V₃ (incubatorConst r * b k ^ 2 - 1)

/-! ### Counting -/

section Counting

variable {G : SimpleGraph V} [DecidableRel G.Adj]

-- Double counting of the edges between two sets.
private theorem sum_card_inter_comm (S T : Finset V) :
    ∑ v ∈ S, (G.neighborFinset v ∩ T).card = ∑ w ∈ T, (G.neighborFinset w ∩ S).card := by
  have h1 : ∀ v, (G.neighborFinset v ∩ T).card = ∑ w ∈ T, if G.Adj v w then 1 else 0 := by
    intro v
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext w
    simp [and_comm]
  have h2 : ∀ w, (G.neighborFinset w ∩ S).card = ∑ v ∈ S, if G.Adj v w then 1 else 0 := by
    intro w
    rw [sum_boole, Nat.cast_id]
    congr 1
    ext v
    simp [and_comm, G.adj_comm]
  simp only [h1, h2]
  exact sum_comm

-- The degree as the sum of the numbers of neighbours in the three parts.
private theorem degree_eq_sum_parts {V₁ V₂ V₃ : Finset V} (h12 : Disjoint V₁ V₂)
    (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃) (hU : V₁ ∪ V₂ ∪ V₃ = univ) (v : V) :
    G.degree v = (G.neighborFinset v ∩ V₁).card + (G.neighborFinset v ∩ V₂).card +
      (G.neighborFinset v ∩ V₃).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hN : G.neighborFinset v = G.neighborFinset v ∩ (V₁ ∪ V₂ ∪ V₃) := by
    rw [hU, inter_univ]
  have d12 : Disjoint (G.neighborFinset v ∩ V₁) (G.neighborFinset v ∩ V₂) :=
    h12.mono inter_subset_right inter_subset_right
  have d3 : Disjoint (G.neighborFinset v ∩ V₁ ∪ G.neighborFinset v ∩ V₂)
      (G.neighborFinset v ∩ V₃) :=
    disjoint_union_left.2 ⟨h13.mono inter_subset_right inter_subset_right,
      h23.mono inter_subset_right inter_subset_right⟩
  conv_lhs => rw [hN]
  rw [inter_union_distrib_left, inter_union_distrib_left, card_union_of_disjoint d3,
    card_union_of_disjoint d12]

end Counting

/-! ### Vertices and edges of an incubator -/

section Observation

variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem one_le_ceil_div {r : ℝ} (hr : 1 < r) : 1 ≤ ⌈r ^ 2 / (r - 1)⌉₊ :=
  Nat.one_le_iff_ne_zero.2 fun h => by
    rw [Nat.ceil_eq_zero] at h
    have : 0 < r ^ 2 / (r - 1) := div_pos (by positivity) (by linarith)
    linarith

private theorem incubatorConst_ge {r : ℝ} (hr : 1 < r) : (26 : ℝ) ≤ incubatorConst r := by
  have := one_le_ceil_div hr
  simp only [incubatorConst, Nat.cast_mul, Nat.cast_ofNat]
  have h : (1 : ℝ) ≤ ⌈r ^ 2 / (r - 1)⌉₊ := by exact_mod_cast this
  linarith

private theorem le_incubatorConst {r : ℝ} (hr : 1 < r) : 26 * r ≤ incubatorConst r := by
  simp only [incubatorConst, Nat.cast_mul, Nat.cast_ofNat]
  have h1 : r ≤ r ^ 2 / (r - 1) := by
    rw [le_div_iff₀ (by linarith)]
    nlinarith
  have h2 := Nat.le_ceil (r ^ 2 / (r - 1))
  linarith

-- The vertices and edges of an incubator, counted exactly.
private theorem card_and_edges {r : ℝ} {b : ℕ → ℕ} {k : ℕ} (hG : IsIncubator r b G k) :
    Fintype.card V = k * ⌈r * Real.sqrt (incubatorConst r) * b k⌉₊ + k + incubatorConst r * k ∧
      2 * G.edgeFinset.card = 2 * (k * ⌈r * Real.sqrt (incubatorConst r) * b k⌉₊) +
        2 * (incubatorConst r * k * b k ^ 2) +
          incubatorConst r * k * (incubatorConst r * b k ^ 2 - 1) := by
  obtain ⟨_, _, V₁, V₂, V₃, h12, h13, h23, hU, hc1, hc2, hc3, ⟨_, ⟨a, ha⟩, he12⟩,
    ⟨_, ⟨a', ha'⟩, he23⟩, hV1, hV2, hV13, ⟨hreg, _⟩⟩ := hG
  set N := ⌈r * Real.sqrt (incubatorConst r) * b k⌉₊
  set β := incubatorConst r
  refine ⟨?_, ?_⟩
  · rw [← card_univ, ← hU, card_union_of_disjoint (disjoint_union_left.2 ⟨h13, h23⟩),
      card_union_of_disjoint h12, hc1, hc2, hc3]
  · rw [← G.sum_degrees_eq_twice_card_edges, ← hU,
      sum_union (disjoint_union_left.2 ⟨h13, h23⟩), sum_union h12]
    simp only [degree_eq_sum_parts h12 h13 h23 hU, sum_add_distrib]
    -- the empty parts
    have z11 : ∑ v ∈ V₁, (G.neighborFinset v ∩ V₁).card = 0 :=
      sum_eq_zero fun v hv => card_eq_zero.2 (eq_empty_of_forall_notMem fun w hw => by
        simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact hV1 v hv w hw.2 hw.1)
    have z13 : ∑ v ∈ V₁, (G.neighborFinset v ∩ V₃).card = 0 :=
      sum_eq_zero fun v hv => card_eq_zero.2 (eq_empty_of_forall_notMem fun w hw => by
        simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact hV13 v hv w hw.2 hw.1)
    have z22 : ∑ v ∈ V₂, (G.neighborFinset v ∩ V₂).card = 0 :=
      sum_eq_zero fun v hv => card_eq_zero.2 (eq_empty_of_forall_notMem fun w hw => by
        simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hw
        exact hV2 v hv w hw.2 hw.1)
    have z31 : ∑ v ∈ V₃, (G.neighborFinset v ∩ V₁).card = 0 := by
      rw [← sum_card_inter_comm]; exact z13
    have e21 : ∑ v ∈ V₂, (G.neighborFinset v ∩ V₁).card = k * N := by
      rw [← sum_card_inter_comm]; exact he12
    have e32 : ∑ v ∈ V₃, (G.neighborFinset v ∩ V₂).card = β * k * b k ^ 2 := by
      rw [← sum_card_inter_comm]; exact he23
    have e33 : ∑ v ∈ V₃, (G.neighborFinset v ∩ V₃).card = β * k * (β * b k ^ 2 - 1) := by
      rw [sum_congr rfl hreg, sum_const, hc3, smul_eq_mul]
    rw [z11, z13, z22, z31, e21, e32, e33, he12, he23]
    ring

/-- **Vertices and edges of an incubator.** Let `r > 1`, `β = 26 ⌈r² / (r - 1)⌉`, and let `G` be an
incubator with branching factor `b` and parameter `k` (`IsIncubator`) with `n` vertices and `m`
edges. If `b(k) ≥ β / r`, then
1. `k r √β b(k) ≤ n ≤ 2 k r √β b(k)`,
2. `β² k b(k)² / 2 ≤ m ≤ β² k b(k)²`, and
3. `β √β b(k) / (4 r) ≤ m / n ≤ β √β b(k) / r`, where `β √β = β^{3/2}`.

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read), Observation 8. -/
theorem card_edgeFinset_div_card_bounds {r : ℝ} (hr : 1 < r) {b : ℕ → ℕ} {k : ℕ}
    (hG : IsIncubator r b G k) (hb : (incubatorConst r : ℝ) / r ≤ b k) :
    k * r * Real.sqrt (incubatorConst r) * b k ≤ Fintype.card V ∧
      (Fintype.card V : ℝ) ≤ 2 * k * r * Real.sqrt (incubatorConst r) * b k ∧
      (incubatorConst r : ℝ) ^ 2 * k * b k ^ 2 / 2 ≤ G.edgeFinset.card ∧
      (G.edgeFinset.card : ℝ) ≤ (incubatorConst r : ℝ) ^ 2 * k * b k ^ 2 ∧
      (incubatorConst r : ℝ) * Real.sqrt (incubatorConst r) * b k / (4 * r) ≤
        (G.edgeFinset.card : ℝ) / Fintype.card V ∧
      (G.edgeFinset.card : ℝ) / Fintype.card V ≤
        (incubatorConst r : ℝ) * Real.sqrt (incubatorConst r) * b k / r := by
  obtain ⟨hn, hm⟩ := card_and_edges hG
  obtain ⟨hk1, hb1, -⟩ := hG
  set β : ℝ := (incubatorConst r : ℝ) with hβ
  set s := Real.sqrt β
  set B : ℝ := (b k : ℝ)
  set K : ℝ := (k : ℝ)
  have hr0 : 0 < r := by linarith
  have hβ26 : 26 ≤ β := incubatorConst_ge hr
  have hβr : 26 * r ≤ β := le_incubatorConst hr
  have hs2 : s ^ 2 = β := Real.sq_sqrt (by linarith)
  have hs5 : 5 ≤ s := by
    rw [show (5 : ℝ) = Real.sqrt 25 by rw [show (25 : ℝ) = 5 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by linarith)
  have hB1 : 1 ≤ B := by simp only [B]; exact_mod_cast hb1
  have hK1 : 1 ≤ K := by simp only [K]; exact_mod_cast hk1
  have hBr : β ≤ r * B := by rwa [div_le_iff₀ hr0, mul_comm] at hb
  set x := r * s * B with hx
  have hxβ : β * s ≤ x := by
    simp only [hx]
    nlinarith [mul_le_mul_of_nonneg_right hBr (show 0 ≤ s by positivity)]
  set N := ⌈r * s * B⌉₊
  have hN1 : x ≤ N := Nat.le_ceil _
  have hN2 : (N : ℝ) < x + 1 := Nat.ceil_lt_add_one (by positivity)
  -- the vertices
  have hnR : (Fintype.card V : ℝ) = K * N + K + β * K := by
    rw [hn]; push_cast; ring
  -- the edges
  have hβb : 1 ≤ incubatorConst r * b k ^ 2 := by
    have : 1 ≤ incubatorConst r := by
      have := incubatorConst_ge hr; exact_mod_cast (show (1 : ℝ) ≤ incubatorConst r by linarith)
    exact one_le_mul this (Nat.one_le_pow _ _ hb1)
  have hmR : 2 * (G.edgeFinset.card : ℝ) = 2 * (K * N) + 2 * (β * K * B ^ 2) +
      β * K * (β * B ^ 2 - 1) := by
    have := congrArg (fun z : ℕ => (z : ℝ)) hm
    simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_pow,
      Nat.cast_sub hβb, Nat.cast_one] at this
    rw [this]
  have hx0 : 0 < x := by positivity
  have hn_low : K * x ≤ Fintype.card V := by
    rw [hnR]; nlinarith
  have hn_up : (Fintype.card V : ℝ) ≤ 2 * K * x := by
    rw [hnR]
    have : β + 2 ≤ x := by nlinarith
    nlinarith
  have hm_low : β ^ 2 * K * B ^ 2 / 2 ≤ G.edgeFinset.card := by
    have h1 : 0 ≤ K * N := by positivity
    have hB2 : (1 : ℝ) ≤ B ^ 2 := by nlinarith
    have h2 : β * K / 2 ≤ β * K * B ^ 2 := by
      nlinarith [mul_le_mul_of_nonneg_left hB2 (show 0 ≤ β * K by positivity)]
    nlinarith
  have hm_up : (G.edgeFinset.card : ℝ) ≤ β ^ 2 * K * B ^ 2 := by
    have hrb : r ≤ β / 26 := by linarith
    have hsβ : s ≤ β := by
      rw [← hs2]
      exact le_self_pow₀ (by linarith) (by norm_num)
    have hx' : x ≤ β ^ 2 * B ^ 2 / 26 := by
      simp only [hx]
      have : r * s * B ≤ β / 26 * β * B := by
        have h1 : r * s ≤ β / 26 * β := mul_le_mul hrb hsβ (by positivity) (by positivity)
        exact mul_le_mul_of_nonneg_right h1 (by positivity)
      nlinarith
    have hK0 : 0 ≤ K := by linarith
    have hN' : (N : ℝ) ≤ β ^ 2 * B ^ 2 / 26 + 1 := by linarith
    have hKN : K * N ≤ K * (β ^ 2 * B ^ 2 / 26 + 1) := mul_le_mul_of_nonneg_left hN' hK0
    have hβB2 : β * B ^ 2 ≤ β ^ 2 * B ^ 2 / 26 := by
      have h := mul_le_mul_of_nonneg_right hβ26 (show 0 ≤ β * B ^ 2 by positivity)
      have e : β * (β * B ^ 2) = β ^ 2 * B ^ 2 := by ring
      rw [e] at h
      linarith
    have hKβB2 : K * (β * B ^ 2) ≤ K * (β ^ 2 * B ^ 2 / 26) :=
      mul_le_mul_of_nonneg_left hβB2 hK0
    have hKβ2 : 2 * K ≤ β * K := mul_le_mul_of_nonneg_right (by linarith) hK0
    have hpos : 0 ≤ β ^ 2 * K * B ^ 2 := by positivity
    linarith
  have ex1 : K * r * s * B = K * x := by rw [hx]; ring
  have ex2 : 2 * K * r * s * B = 2 * K * x := by rw [hx]; ring
  refine ⟨by rw [ex1]; exact hn_low, by rw [ex2]; exact hn_up, hm_low, hm_up, ?_, ?_⟩
  · -- `m / n ≥ β √β b / (4 r)`
    have hn0 : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hn_low
    rw [div_le_div_iff₀ (by positivity) hn0]
    have e2 : β * s * B * (2 * K * x) = (β ^ 2 * K * B ^ 2 / 2) * (4 * r) := by
      rw [hx]
      linear_combination (2 * β * K * B ^ 2 * r) * hs2
    calc β * s * B * Fintype.card V ≤ β * s * B * (2 * K * x) :=
          mul_le_mul_of_nonneg_left hn_up (by positivity)
      _ = (β ^ 2 * K * B ^ 2 / 2) * (4 * r) := e2
      _ ≤ G.edgeFinset.card * (4 * r) := mul_le_mul_of_nonneg_right hm_low (by positivity)
  · -- `m / n ≤ β √β b / r`
    have hn0 : (0 : ℝ) < Fintype.card V := lt_of_lt_of_le (by positivity) hn_low
    rw [div_le_div_iff₀ hn0 hr0]
    have e2 : β * s * B * (K * x) = (β ^ 2 * K * B ^ 2) * r := by
      rw [hx]
      linear_combination (β * K * B ^ 2 * r) * hs2
    calc (G.edgeFinset.card : ℝ) * r ≤ (β ^ 2 * K * B ^ 2) * r :=
          mul_le_mul_of_nonneg_right hm_up hr0.le
      _ = β * s * B * (K * x) := e2.symm
      _ ≤ β * s * B * Fintype.card V := mul_le_mul_of_nonneg_left hn_low (by positivity)

end Observation

/-! ### Dense incubators -/

section Dense

-- A dense incubator is connected: its part `V₃` is a clique, every vertex of `V₂` has a neighbour
-- in `V₃`, and every vertex of `V₁` has a neighbour in `V₂`.
private theorem connected_of_isIncubator {r : ℝ} (hr : 1 < r) {b : ℕ → ℕ} {G : SimpleGraph V}
    [DecidableRel G.Adj] {k : ℕ} (hG : IsIncubator r b G k) (hbk : b k ^ 2 = k) :
    G.Connected := by
  obtain ⟨hk1, hb1, V₁, V₂, V₃, h12, h13, h23, hU, hc1, hc2, hc3, ⟨⟨a1, ha1⟩, _, he12⟩,
    ⟨⟨a2, ha2⟩, _, he23⟩, _, _, _, ⟨hreg, _⟩⟩ := hG
  have hβ : 26 ≤ incubatorConst r := by have := incubatorConst_ge hr; exact_mod_cast this
  -- `V₃` is a clique
  have hclique : ∀ u ∈ V₃, ∀ v ∈ V₃, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    have hsub : G.neighborFinset u ∩ V₃ ⊆ V₃.erase u := fun w hw => by
      simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hw
      exact mem_erase.2 ⟨fun h => G.irrefl (h ▸ hw.1), hw.2⟩
    have hcard : (G.neighborFinset u ∩ V₃).card = (V₃.erase u).card := by
      rw [hreg u hu, card_erase_of_mem hu, hc3, hbk]
    have heq := eq_of_subset_of_card_le hsub hcard.ge
    have : v ∈ G.neighborFinset u ∩ V₃ := by rw [heq]; exact mem_erase.2 ⟨Ne.symm huv, hv⟩
    simpa using (mem_inter.1 this).1
  -- every vertex of `V₂` has a neighbour in `V₃`
  have ha2pos : 1 ≤ a2 := by
    rw [sum_congr rfl ha2, sum_const, hc2, smul_eq_mul] at he23
    by_contra h
    push Not at h
    have : a2 = 0 := by omega
    rw [this, mul_zero] at he23
    have : 1 ≤ incubatorConst r * k * b k ^ 2 :=
      one_le_mul (one_le_mul (by omega) hk1) (Nat.one_le_pow _ _ hb1)
    omega
  have h2 : ∀ v ∈ V₂, ∃ w ∈ V₃, G.Adj v w := fun v hv => by
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < (G.neighborFinset v ∩ V₃).card by rw [ha2 v hv]; omega)
    simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1⟩
  -- every vertex of `V₁` has a neighbour in `V₂`
  have hN1 : 1 ≤ ⌈r * Real.sqrt (incubatorConst r) * b k⌉₊ := by
    refine Nat.one_le_iff_ne_zero.2 fun h => ?_
    rw [Nat.ceil_eq_zero] at h
    have : 0 < r * Real.sqrt (incubatorConst r) * b k := by
      have hsq : 0 < Real.sqrt (incubatorConst r) := Real.sqrt_pos.2 (by
        have := incubatorConst_ge hr; linarith)
      have hbk' : (0 : ℝ) < b k := by exact_mod_cast hb1
      have hr0 : 0 < r := by linarith
      positivity
    linarith
  have ha1pos : 1 ≤ a1 := by
    rw [sum_congr rfl ha1, sum_const, hc1, smul_eq_mul] at he12
    have hpos : 0 < k * ⌈r * Real.sqrt (incubatorConst r) * b k⌉₊ := by positivity
    by_contra h
    push Not at h
    have : a1 = 0 := by omega
    rw [this, mul_zero] at he12
    omega
  have h1 : ∀ v ∈ V₁, ∃ w ∈ V₂, G.Adj v w := fun v hv => by
    obtain ⟨w, hw⟩ := card_pos.1 (show 0 < (G.neighborFinset v ∩ V₂).card by rw [ha1 v hv]; omega)
    simp only [mem_inter, SimpleGraph.mem_neighborFinset] at hw
    exact ⟨w, hw.2, hw.1⟩
  -- a base vertex in `V₃`
  obtain ⟨w₀, hw₀⟩ : V₃.Nonempty := card_pos.1 (by rw [hc3]; positivity)
  have hreach3 : ∀ v ∈ V₃, G.Reachable v w₀ := fun v hv => by
    by_cases h : v = w₀
    · subst h; rfl
    · exact (hclique v hv w₀ hw₀ h).reachable
  have hreach : ∀ v, G.Reachable v w₀ := by
    intro v
    have hv : v ∈ V₁ ∪ V₂ ∪ V₃ := by rw [hU]; exact mem_univ v
    rcases mem_union.1 hv with hv | hv
    · rcases mem_union.1 hv with hv | hv
      · obtain ⟨c, hc, hvc⟩ := h1 v hv
        obtain ⟨w, hw, hcw⟩ := h2 c hc
        exact hvc.reachable.trans (hcw.reachable.trans (hreach3 w hw))
      · obtain ⟨w, hw, hvw⟩ := h2 v hv
        exact hvw.reachable.trans (hreach3 w hw)
    · exact hreach3 v hv
  have : Nonempty V := ⟨w₀⟩
  exact ⟨fun u v => (hreach u).trans (hreach v).symm⟩

-- The arcs of the dense incubator: `k` stars with `L` leaves each (the leaf `(s, l)` is joined to
-- the centre `s`), every centre joined to every vertex of a clique of size `M`.
def denseAdj {k L M : ℕ} : (Fin k × Fin L) ⊕ (Fin k ⊕ Fin M) →
    (Fin k × Fin L) ⊕ (Fin k ⊕ Fin M) → Prop
  | Sum.inl p, Sum.inr (Sum.inl s) => p.1 = s
  | Sum.inr (Sum.inl s), Sum.inl p => p.1 = s
  | Sum.inr (Sum.inl _), Sum.inr (Sum.inr _) => True
  | Sum.inr (Sum.inr _), Sum.inr (Sum.inl _) => True
  | Sum.inr (Sum.inr a), Sum.inr (Sum.inr a') => a ≠ a'
  | _, _ => False

-- The dense incubator.
def denseGraph (k L M : ℕ) : SimpleGraph ((Fin k × Fin L) ⊕ (Fin k ⊕ Fin M)) where
  Adj := denseAdj
  symm := ⟨fun x y h => by
    rcases x with p | s | a <;> rcases y with q | t | c <;> simp only [denseAdj] at h ⊢
    all_goals first | exact h | exact Ne.symm h⟩
  loopless := ⟨fun x h => by rcases x with p | s | a <;> simp_all [denseAdj]⟩

instance (k L M : ℕ) : DecidableRel (denseGraph k L M).Adj := fun x y => by
  rcases x with p | s | a <;> rcases y with q | t | c <;>
    simp only [denseGraph, denseAdj] <;> infer_instance

-- A real number `x ≥ 26` and a natural number `t ≥ 1` with `t ≤ x^{1/3}` satisfy `t ≤ x / 2`.
private theorem le_half_of_le_rpow {x : ℝ} (hx : 26 ≤ x) {t : ℕ} (ht : 1 ≤ t)
    (h : (t : ℝ) ≤ x ^ ((1 : ℝ) / 3)) : (t : ℝ) ≤ x / 2 := by
  have e : (x ^ ((1 : ℝ) / 3)) ^ (3 : ℕ) = x := by
    rw [← Real.rpow_mul_natCast (by linarith)]
    norm_num
  have h3 : (t : ℝ) ^ 3 ≤ x := (pow_le_pow_left₀ (Nat.cast_nonneg t) h 3).trans_eq e
  rcases Nat.lt_or_ge t 2 with h2 | h2
  · have : (t : ℝ) ≤ 1 := by exact_mod_cast (show t ≤ 1 by omega)
    linarith
  · have ht2 : (2 : ℝ) ≤ t := by exact_mod_cast h2
    have h4 : (4 : ℝ) ≤ (t : ℝ) ^ 2 := by nlinarith
    have h5 : (t : ℝ) * 4 ≤ (t : ℝ) * (t : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg t)
    have e2 : (t : ℝ) * (t : ℝ) ^ 2 = (t : ℝ) ^ 3 := by ring
    linarith

-- The dense incubator with parameter `j²` is an incubator for the branching factor `⌊√·⌋`.
private theorem isIncubator_denseGraph {r : ℝ} (hr : 1 < r) {j : ℕ} (hj : 1 ≤ j) :
    IsIncubator r Nat.sqrt (denseGraph (j ^ 2) ⌈r * Real.sqrt (incubatorConst r) * j⌉₊
      (incubatorConst r * j ^ 2)) (j ^ 2) := by
  set k := j ^ 2
  set L := ⌈r * Real.sqrt (incubatorConst r) * j⌉₊
  set M := incubatorConst r * j ^ 2
  have hsq : Nat.sqrt k = j := Nat.sqrt_eq' j
  have hk1 : 1 ≤ k := Nat.one_le_pow _ _ hj
  have hβ : 26 ≤ incubatorConst r := by have := incubatorConst_ge hr; exact_mod_cast this
  have hM : 26 ≤ M := le_trans hβ (Nat.le_mul_of_pos_right _ (by positivity))
  set G := denseGraph k L M
  set V₁ : Finset ((Fin k × Fin L) ⊕ (Fin k ⊕ Fin M)) := univ.map Function.Embedding.inl with hV₁
  set V₂ : Finset ((Fin k × Fin L) ⊕ (Fin k ⊕ Fin M)) :=
    univ.map (Function.Embedding.inl.trans Function.Embedding.inr) with hV₂
  set V₃ : Finset ((Fin k × Fin L) ⊕ (Fin k ⊕ Fin M)) :=
    univ.map (Function.Embedding.inr.trans Function.Embedding.inr) with hV₃
  have m1 : ∀ x, x ∈ V₁ ↔ ∃ p, x = Sum.inl p := fun x => by
    rcases x with p | s | a <;> simp [hV₁]
  have m2 : ∀ x, x ∈ V₂ ↔ ∃ s, x = Sum.inr (Sum.inl s) := fun x => by
    rcases x with p | s | a <;> simp [hV₂]
  have m3 : ∀ x, x ∈ V₃ ↔ ∃ a, x = Sum.inr (Sum.inr a) := fun x => by
    rcases x with p | s | a <;> simp [hV₃]
  have hadj : ∀ x y, G.Adj x y ↔ denseAdj x y := fun _ _ => Iff.rfl
  -- the neighbourhoods
  have n12 : ∀ p : Fin k × Fin L, G.neighborFinset (Sum.inl p) ∩ V₂ = {Sum.inr (Sum.inl p.1)} := by
    intro p; ext x
    rcases x with q | t | c <;> simp [m2, hadj, denseAdj, eq_comm]
  have n21 : ∀ s : Fin k, (G.neighborFinset (Sum.inr (Sum.inl s)) ∩ V₁).card = L := by
    intro s
    have : G.neighborFinset (Sum.inr (Sum.inl s)) ∩ V₁ = (({s} : Finset (Fin k)) ×ˢ
        (univ : Finset (Fin L))).map Function.Embedding.inl := by
      ext x
      rcases x with ⟨a, l⟩ | t | c <;>
        simp only [mem_inter, SimpleGraph.mem_neighborFinset, hadj, denseAdj, m1, Sum.inl.injEq,
          exists_eq', and_true, singleton_product, mem_map, mem_univ,
          Function.Embedding.sectR_apply, true_and, Function.Embedding.inl_apply, exists_eq_right,
          Prod.mk.injEq, reduceCtorEq, exists_false, and_self, and_false]
      exact eq_comm
    rw [this, card_map, card_product, card_singleton, card_univ, Fintype.card_fin, one_mul]
  have n23 : ∀ s : Fin k, G.neighborFinset (Sum.inr (Sum.inl s)) ∩ V₃ = V₃ := by
    intro s; ext x
    rcases x with q | t | c <;> simp [m3, hadj, denseAdj]
  have n32 : ∀ a : Fin M, G.neighborFinset (Sum.inr (Sum.inr a)) ∩ V₂ = V₂ := by
    intro a; ext x
    rcases x with q | t | c <;> simp [m2, hadj, denseAdj]
  have n33 : ∀ a : Fin M, G.neighborFinset (Sum.inr (Sum.inr a)) ∩ V₃ =
      V₃.erase (Sum.inr (Sum.inr a)) := by
    intro a; ext x
    rcases x with q | t | c <;> simp [m3, hadj, denseAdj, eq_comm]
  have c1 : V₁.card = k * L := by simp [hV₁]
  have c2 : V₂.card = k := by simp [hV₂]
  have c3 : V₃.card = M := by simp [hV₃]
  refine ⟨hk1, by rw [hsq]; exact hj, V₁, V₂, V₃, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_⟩
  · rw [disjoint_left]; intro x h1 h2
    obtain ⟨p, rfl⟩ := (m1 x).1 h1; obtain ⟨s, h⟩ := (m2 _).1 h2; cases h
  · rw [disjoint_left]; intro x h1 h2
    obtain ⟨p, rfl⟩ := (m1 x).1 h1; obtain ⟨s, h⟩ := (m3 _).1 h2; cases h
  · rw [disjoint_left]; intro x h1 h2
    obtain ⟨s, rfl⟩ := (m2 x).1 h1; obtain ⟨a, h⟩ := (m3 _).1 h2; cases h
  · ext x; rcases x with p | s | a <;> simp [m1, m2, m3]
  · rw [c1, hsq]
  · exact c2
  · rw [c3]
  · -- `G[V₁, V₂]`
    have hl : ∀ v ∈ V₁, (G.neighborFinset v ∩ V₂).card = 1 := fun v hv => by
      obtain ⟨p, rfl⟩ := (m1 v).1 hv; rw [n12, card_singleton]
    refine ⟨⟨1, hl⟩, ⟨L, ?_⟩, ?_⟩
    · intro w hw
      obtain ⟨s, rfl⟩ := (m2 w).1 hw
      exact n21 s
    · rw [sum_congr rfl hl, sum_const, c1, smul_eq_mul, mul_one, hsq]
  · -- `G[V₂, V₃]`
    have hc : ∀ v ∈ V₂, (G.neighborFinset v ∩ V₃).card = M := fun v hv => by
      obtain ⟨s, rfl⟩ := (m2 v).1 hv; rw [n23, c3]
    refine ⟨⟨M, hc⟩, ⟨k, ?_⟩, ?_⟩
    · intro w hw
      obtain ⟨a, rfl⟩ := (m3 w).1 hw
      rw [n32, c2]
    · rw [sum_congr rfl hc, sum_const, c2, smul_eq_mul, hsq]
      ring
  · intro u hu v hv
    obtain ⟨p, rfl⟩ := (m1 u).1 hu; obtain ⟨q, rfl⟩ := (m1 v).1 hv
    exact fun h => h
  · intro u hu v hv
    obtain ⟨s, rfl⟩ := (m2 u).1 hu; obtain ⟨t, rfl⟩ := (m2 v).1 hv
    exact fun h => h
  · intro u hu v hv
    obtain ⟨p, rfl⟩ := (m1 u).1 hu; obtain ⟨a, rfl⟩ := (m3 v).1 hv
    exact fun h => h
  · -- `G[V₃]` is a clique
    have hdeg : incubatorConst r * Nat.sqrt k ^ 2 - 1 = M - 1 := by rw [hsq]
    rw [hdeg]
    refine ⟨fun v hv => ?_, fun S hS hSne hScard => ?_⟩
    · obtain ⟨a, rfl⟩ := (m3 v).1 hv
      rw [n33, card_erase_of_mem hv, c3]
    · have hrow : ∀ v ∈ S, G.neighborFinset v ∩ (V₃ \ S) = V₃ \ S := by
        intro v hv
        obtain ⟨a, rfl⟩ := (m3 v).1 (hS hv)
        ext x
        simp only [mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset]
        constructor
        · exact fun h => h.2
        · intro h
          refine ⟨?_, h⟩
          obtain ⟨c, rfl⟩ := (m3 x).1 h.1
          have hne : a ≠ c := fun hac => h.2 (hac ▸ hv)
          simpa [hadj, denseAdj] using hne
      rw [sum_congr rfl fun v hv => by rw [hrow v hv], sum_const, nsmul_eq_mul,
        card_sdiff_of_subset hS, c3]
      have hSle : S.card ≤ M := (card_le_card hS).trans_eq c3
      have hS1 : 1 ≤ S.card := card_pos.2 hSne
      rw [c3] at hScard
      have hM' : (26 : ℝ) ≤ M := by exact_mod_cast hM
      have hhalf := le_half_of_le_rpow hM' hS1 hScard
      rw [Nat.cast_sub hSle, Nat.cast_sub (by omega : 1 ≤ M), Nat.cast_one]
      have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
      nlinarith

/-- **Dense incubators.** Let `r > 1`, `β = 26 ⌈r² / (r - 1)⌉`, and let the branching factor be
`b(k) = ⌊√k⌋`.
1. For every `j ≥ 1`, the graph of `k = j²` stars with `⌈r √β j⌉` leaves each, whose `k` centres
   are all joined to every vertex of a clique of `β k` vertices (`denseGraph`), is an incubator
   with branching factor `b` and parameter `k` (`IsIncubator`).
2. Every incubator with branching factor `b` whose parameter `k` is a perfect square is connected.

Source: L. A. Goldberg, J. Lapinskas, J. Lengler, F. Meier, K. Panagiotou and P. Pfister,
*Asymptotically optimal amplifiers for the Moran process*, Theoretical Computer Science 758 (2019)
73–93, numbering of arXiv:1611.04209v4 (the version read): §1, after Theorem 2, which describes the
dense incubator with parameter `k` for every perfect square `k`; Theorem 2, which calls its family
`D_r` of dense incubators, those with `b(k) ≥ b₀`, connected graphs; and the proof of Theorem 2,
which notes that for a perfect square `k` the part `G[V₂, V₃]` of an incubator is complete
bipartite and `G[V₃]` is a clique. Connectedness for every perfect-square parameter, beyond the
family `D_r`, is derived here. -/
theorem isIncubator_denseGraph_and_connected {r : ℝ} (hr : 1 < r) :
    (∀ j : ℕ, 1 ≤ j → IsIncubator r Nat.sqrt
      (denseGraph (j ^ 2) ⌈r * Real.sqrt (incubatorConst r) * j⌉₊ (incubatorConst r * j ^ 2))
      (j ^ 2)) ∧
    ∀ {W : Type*} [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj] (k : ℕ),
      IsIncubator r Nat.sqrt G k → Nat.sqrt k ^ 2 = k → G.Connected :=
  ⟨fun _ hj => isIncubator_denseGraph hr hj, fun _ _ _ hG hk => connected_of_isIncubator hr hG hk⟩

end Dense

end Domains.Biology.Ecology.MoranIncubators
