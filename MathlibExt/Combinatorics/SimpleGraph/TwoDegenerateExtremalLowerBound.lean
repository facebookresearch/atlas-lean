/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Degeneracy
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import MathlibExt.Combinatorics.SimpleGraph.ExtremalSampledOrders
import all MathlibExt.Combinatorics.ErdosProblem146
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Both color classes in the two-degenerate extremal example

The proof uses the same pair-layer graph and the same sampled orders as the existing refutation
of Erdős Problem 146. Two adjacent vertices below the last layer have degree at least three:
pairing either one with any other vertex of its layer gives a different child. Their colors
exhaust the two-color palette. To transfer the sampled estimate to all orders, it suffices that
the retention probabilities decrease when the dimension increases by one.
-/

namespace SimpleGraph

open Filter Finset
open MathlibExt.Combinatorics.ErdosProblem146Wanted.DegenerateExtremalClaim_refuted

open scoped Classical in
private lemma degree_in_nonterminal_layer {m d i : ℕ} (hm : 4 ≤ m) (hi : i < d)
    (v : PairLayer m i) :
    3 ≤ (pairParentSystem m d).graph.degree (pairLayerEmbedding m d i (by omega) v) := by
  classical
  let others := (univ : Finset (PairLayer m i)).erase v
  let child (u : others) : PairLayer m (i + 1) :=
    ⟨{u.val, v}, card_pair ((mem_erase.mp u.property).1)⟩
  let put := pairLayerEmbedding m d (i + 1) (by omega)
  let root := pairLayerEmbedding m d i (by omega) v
  let G := (pairParentSystem m d).graph
  have hadj (u : others) : G.Adj root (put (child u)) :=
    (pairGraph_parent_child_adj m d i (by omega) _ _ (by simp [child])).symm
  let f (u : others) : G.neighborSet root := ⟨_, hadj u⟩
  have hf : Function.Injective f := by
    intro u w h
    have hpair := congrArg Subtype.val (put.injective (congrArg Subtype.val h))
    change ({u.val, v} : Finset _) = {w.val, v} at hpair
    have hmem : u.val ∈ ({w.val, v} : Finset _) := hpair ▸ mem_insert_self _ _
    apply Subtype.ext
    exact (mem_insert.mp hmem).resolve_right fun he =>
      (mem_erase.mp u.property).1 (mem_singleton.mp he)
  have hcard := Fintype.card_le_of_injective f hf
  have ho : others.card = Fintype.card (PairLayer m i) - 1 := by simp [others]
  rw [Fintype.card_coe, ho] at hcard
  have hsize := pairLayer_card_ge_base m i hm
  change 3 ≤ G.degree root
  rw [← G.card_neighborSet_eq_degree root]
  omega

open scoped Classical in
private lemma pairGraph_color_witness {m d : ℕ} (hm : 4 ≤ m) (hd : 2 ≤ d)
    (c : (pairGraphOverFin m d).Coloring (Fin 2)) (side : Fin 2) :
    ∃ v, c v = side ∧ 3 ≤ (pairGraphOverFin m d).degree v := by
  classical
  let a : Fin m := ⟨0, by omega⟩
  let b : Fin m := ⟨1, by omega⟩
  have hab : a ≠ b := Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)
  let pair : PairLayer m 1 := ⟨{a, b}, card_pair hab⟩
  let x := pairLayerEmbedding m d 0 (by omega) a
  let y := pairLayerEmbedding m d 1 (by omega) pair
  have hxy : (pairParentSystem m d).graph.Adj x y :=
    (pairGraph_parent_child_adj m d 0 (by omega) pair a (Finset.mem_insert_self _ _)).symm
  let e : (pairParentSystem m d).graph ≃g pairGraphOverFin m d := pairGraphOverFinIso m d
  have hne := c.valid (e.map_adj_iff.mpr hxy)
  by_cases hx : c (e x) = side
  · exact ⟨e x, hx, (e.degree_eq x).symm ▸ degree_in_nonterminal_layer hm (i := 0) (by omega) a⟩
  · have hy : c (e y) = side := by omega
    exact ⟨e y, hy, (e.degree_eq y).symm ▸ degree_in_nonterminal_layer hm (i := 1) (by omega) pair⟩

private lemma sampled_order_succ_le (j : ℕ) :
    manuscriptVertexCount (j + 1) ≤ 2 * manuscriptVertexCount j := by
  have hret : hammingRetentionProbability (j + 1) ≤ hammingRetentionProbability j := by
    unfold hammingRetentionProbability
    apply Real.exp_le_exp.mpr
    push_cast
    nlinarith [mul_pos midpointBeta_pos log_two_pos]
  unfold manuscriptVertexCount
  apply Nat.ceil_le.mpr
  push_cast
  rw [pow_succ]
  have hupper := Nat.le_ceil (3 * hammingRetentionProbability j * (((2 ^ j : ℕ) : ℝ)))
  push_cast at hupper
  nlinarith [mul_le_mul_of_nonneg_right hret (by positivity : 0 ≤ (2 : ℝ) ^ j)]

open scoped Classical in
/-- **Quantitative counterexample for two-degenerate bipartite graphs.** There is a
finite connected bipartite $2$-degenerate graph $H$ such that every proper two-coloring has a
vertex of degree at least three in each color class. For this same $H$ there are $c,\varepsilon>0$
with $\operatorname{ex}(n;H)\ge c n^{3/2+\varepsilon}$ for all sufficiently large $n$.

Sources:
- E. W. Weisstein, [*Erdős Degeneracy Conjecture*](https://mathworld.wolfram.com/ErdosDegeneracyConjecture.html),
  paragraph on the $r=2$ disproof, restates OpenAI's lower bound for a fixed connected bipartite
  $2$-degenerate graph at every sufficiently large order. This is a restatement, not a separate
  proof. The entry does not state the condition on every proper two-coloring; it is proved here.
- N. Alon, M. Krivelevich and B. Sudakov, *Turán Numbers of Bipartite Graphs and Related
  Ramsey-Type Questions*, [Corollary 2.3, p. 480](https://people.math.ethz.ch/~sudakovb/bipartite-turan-numbers.pdf#page=4),
  give the upper bound when the degrees on one side are bounded. They do not give this
  counterexample. -/
public theorem exists_twoDegenerate_extremal_lower_bound :
    ∃ (q : ℕ) (H : SimpleGraph (Fin q)), H.Connected ∧ H.IsBipartite ∧ H.IsDegenerate 2 ∧
      (∀ coloring : H.Coloring (Fin 2), ∀ side, ∃ v, coloring v = side ∧ 3 ≤ H.degree v) ∧
      ∃ c ε : ℝ, 0 < c ∧ 0 < ε ∧ ∀ᶠ n : ℕ in atTop,
        c * (n : ℝ) ^ ((3 : ℝ) / 2 + ε) ≤ extremalNumber n H := by
  classical
  obtain ⟨m, d, hm, hd, hwidth, hsample⟩ := eventually_manuscriptVertexCount_power_le_extremalNumber
  have hd₂ : 2 ≤ d := by
    by_contra! h
    have hd₁ : d = 1 := by omega
    rw [hd₁, Nat.cast_one, one_mul] at hwidth
    linarith [entropyWindow_eq_certifiedWindowWidth, entropyUpperEndpoint_lt_one,
      entropyLowerEndpoint_pos]
  refine ⟨_, pairGraphOverFin m d, pairGraphOverFin_connected m d (by omega) hd,
    pairGraphOverFin_isBipartite m d, pairGraphOverFin_isTwoDegenerate m d,
    pairGraph_color_witness hm hd₂, (2 : ℝ) ^ (-manuscriptExtremalPower), exponentGain,
    by positivity, exponentGain_pos, ?_⟩
  exact extremalNumber_eventually_rpow_lower_of_sampled_orders _
    (pairGraphOverFin_forall_exists_adj m d hm hd) _ manuscriptVertexCount_tendsto_atTop
    manuscriptExtremalPower_pos
    (Eventually.of_forall sampled_order_succ_le) hsample

end SimpleGraph
