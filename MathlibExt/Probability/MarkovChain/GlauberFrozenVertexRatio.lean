/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.GlauberFrozenBoundary
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Data.Set.Card

/-!
# Freezing one more vertex of a frozen-boundary coloring

Let `G` be a finite simple graph whose vertices all have degree at most `Δ`, color it with the
`q + 1` colors of `Fin (q + 1)`, and let `b` be a proper coloring. For a set `W` of vertices,
`X_W` is the set of proper colorings that agree with `b` off `W`, the state space of the
Glauber dynamics with a frozen boundary. For `v ∈ U`, the colorings of `X_U` that give `v` the
color `b v` are exactly those of `X_{U ∖ {v}}`, and they form at least a fraction
`(1/(q + 1)) (1 - 1/(q + 1 - Δ)) ^ Δ` of `X_U` when `Δ < q + 1`; for `2Δ < q + 1` this
fraction is at least `1/(e (q + 1))`.

## Main results

* `SimpleGraph.glauberFrozenBoundary_freezeVertex_ratio`: the probability that a uniform element
  of `X_U` colors `v` with `b v` is `|X_{U ∖ {v}}| / |X_U|`, with the two lower bounds above.

## Implementation notes

Levin and Peres run heat-bath updates at the neighbors of `v` and then at `v`, each preserving
the uniform law on `X_U`. The proof here counts instead:
* if a set `S` of color maps is closed under recoloring a vertex `w` with any color absent from
  its neighbors, at most a fraction `1/(q + 1 - deg w)` of `S` gives `w` a fixed color, since
  each such map has at least `q + 1 - deg w` recolorings at `w` in `S`, all distinct;
* recoloring the neighbors of `v` in `U` one at a time, at least a fraction
  `(1 - 1/(q + 1 - Δ)) ^ Δ` of `X_U` gives no neighbor of `v` the color `b v`;
* recoloring `v` with `b v` maps those colorings into `X_{U ∖ {v}}`, at most `q + 1` to one.

`X_U` is the second component of `SimpleGraph.glauberFrozenBoundary`, which does not depend on
the indexing `e` of the color maps. That definition needs a nonempty set of update sites, and
`U ∖ {v}` may be empty, so `X_{U ∖ {v}}` is written out as a set.

## References

* D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
  2nd ed., American Mathematical Society (2017), read in the authors' PDF: §14.4.2, Lemma 14.16
  and its proof (p. 210).
-/

@[expose] public section

open Finset
open scoped ENNReal

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

-- The colors absent from the neighbors of `w` in the color map `x`.
private def freeColors (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin (q + 1)) (w : V) :
    Finset (Fin (q + 1)) :=
  univ \ (G.neighborFinset w).image x

omit [DecidableEq V] in
private theorem mem_freeColors {G : SimpleGraph V} [DecidableRel G.Adj] {x : V → Fin (q + 1)}
    {w : V} {c : Fin (q + 1)} : c ∈ freeColors G x w ↔ ∀ u, G.Adj w u → x u ≠ c := by
  simp [freeColors]

omit [DecidableEq V] in
private theorem card_freeColors (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → Fin (q + 1))
    (w : V) : q + 1 - G.degree w ≤ (freeColors G x w).card := by
  unfold freeColors
  rw [card_sdiff, card_univ, Fintype.card_fin]
  have h1 := card_le_card (inter_subset_left (s₁ := (G.neighborFinset w).image x)
    (s₂ := (univ : Finset (Fin (q + 1)))))
  have h2 := card_image_le (s := G.neighborFinset w) (f := x)
  rw [card_neighborFinset_eq_degree] at h2
  omega

-- If `S` is closed under recoloring `w` with a free color, at most a fraction
-- `1 / (q + 1 - deg w)` of `S` gives `w` the color `a`.
private theorem card_filter_apply_eq_mul_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (V → Fin (q + 1))} {w : V}
    (hS : ∀ x ∈ S, ∀ c ∈ freeColors G x w, Function.update x w c ∈ S) (a : Fin (q + 1)) :
    (S.filter fun x => x w = a).card * (q + 1 - G.degree w) ≤ S.card := by
  set T := S.filter fun x => x w = a with hT
  calc T.card * (q + 1 - G.degree w)
      ≤ ∑ x ∈ T, (freeColors G x w).card := by
        rw [← smul_eq_mul, ← sum_const]
        exact sum_le_sum fun x _ => card_freeColors G x w
    _ = (T.sigma fun x => freeColors G x w).card := (card_sigma _ _).symm
    _ ≤ S.card := by
        refine card_le_card_of_injOn (fun p => Function.update p.1 w p.2) ?_ ?_
        · intro p hp
          rw [mem_coe, mem_sigma, hT, mem_filter] at hp
          exact hS _ hp.1.1 _ hp.2
        · rintro ⟨x, c⟩ hp ⟨x', c'⟩ hp' h
          rw [mem_coe, mem_sigma, hT, mem_filter] at hp hp'
          dsimp only at h
          have hc : c = c' := by simpa using congrFun h w
          have e1 : Function.update x w a = x := by rw [← hp.1.2, Function.update_eq_self]
          have e2 : Function.update x' w a = x' := by rw [← hp'.1.2, Function.update_eq_self]
          have hx : x = x' := by
            calc x = Function.update (Function.update x w c) w a := by
                  rw [Function.update_idem, e1]
              _ = Function.update (Function.update x' w c') w a := by rw [h]
              _ = x' := by rw [Function.update_idem, e2]
          subst hc hx
          rfl

-- If `S` is closed under recoloring `v` with a free color, the maps of `S` in which `a` is free
-- at `v` are at most `q + 1` times as many as those giving `v` the color `a`.
private theorem card_filter_free_le {G : SimpleGraph V} [DecidableRel G.Adj]
    {S : Finset (V → Fin (q + 1))} {v : V}
    (hS : ∀ x ∈ S, ∀ c ∈ freeColors G x v, Function.update x v c ∈ S) (a : Fin (q + 1)) :
    (S.filter fun x => a ∈ freeColors G x v).card ≤
      (S.filter fun x => x v = a).card * (q + 1) := by
  calc (S.filter fun x => a ∈ freeColors G x v).card
      ≤ ((S.filter fun x => x v = a) ×ˢ (univ : Finset (Fin (q + 1)))).card := by
        refine card_le_card_of_injOn (fun x => (Function.update x v a, x v)) ?_ ?_
        · intro x hx
          rw [mem_coe, mem_filter] at hx
          rw [mem_coe, mem_product, mem_filter]
          exact ⟨⟨hS x hx.1 a hx.2, Function.update_self ..⟩, mem_univ _⟩
        · intro x _ x' _ h
          simp only [Prod.mk.injEq] at h
          calc x = Function.update (Function.update x v a) v (x v) := by
                rw [Function.update_idem, Function.update_eq_self]
            _ = Function.update (Function.update x' v a) v (x' v) := by rw [h.1, h.2]
            _ = x' := by rw [Function.update_idem, Function.update_eq_self]
    _ = (S.filter fun x => x v = a).card * (q + 1) := by
        rw [card_product, card_univ, Fintype.card_fin]

-- The proper color maps that agree with `b` off `U`.
private def frozenFinset (G : SimpleGraph V) [DecidableRel G.Adj] (b : V → Fin (q + 1))
    (U : Finset V) : Finset (V → Fin (q + 1)) :=
  univ.filter fun x => (∀ ⦃a c⦄, G.Adj a c → x a ≠ x c) ∧ ∀ u ∉ U, x u = b u

private theorem mem_frozenFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → Fin (q + 1)} {U : Finset V} {x : V → Fin (q + 1)} :
    x ∈ frozenFinset G b U ↔ (∀ ⦃a c⦄, G.Adj a c → x a ≠ x c) ∧ ∀ u ∉ U, x u = b u := by
  simp [frozenFinset]

-- Recoloring a vertex of `U` with a free color stays in the frozen set.
private theorem update_mem_frozenFinset {G : SimpleGraph V} [DecidableRel G.Adj]
    {b : V → Fin (q + 1)} {U : Finset V} {x : V → Fin (q + 1)} (hx : x ∈ frozenFinset G b U)
    {w : V} (hw : w ∈ U) {c : Fin (q + 1)} (hc : c ∈ freeColors G x w) :
    Function.update x w c ∈ frozenFinset G b U := by
  rw [mem_frozenFinset] at hx ⊢
  rw [mem_freeColors] at hc
  refine ⟨fun a d had => ?_, fun u hu => ?_⟩
  · by_cases ha : a = w
    · subst ha
      rw [Function.update_self, Function.update_of_ne (G.ne_of_adj had).symm]
      exact (hc d had).symm
    · by_cases hd : d = w
      · subst hd
        rw [Function.update_of_ne ha, Function.update_self]
        exact hc a had.symm
      · rw [Function.update_of_ne ha, Function.update_of_ne hd]
        exact hx.1 had
  · rw [Function.update_of_ne (fun h : u = w => hu (h ▸ hw))]
    exact hx.2 u hu

-- Recoloring the vertices of `F ⊆ U` one at a time: at least a fraction
-- `(1 - 1/(q + 1 - Δ)) ^ |F|` of the frozen set avoids the color `a` on `F`.
private theorem card_avoid_ge {G : SimpleGraph V} [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ w, G.degree w ≤ Δ) (hΔq : Δ < q + 1) (b : V → Fin (q + 1)) {U : Finset V}
    (a : Fin (q + 1)) (F : Finset V) (hFU : F ⊆ U) :
    (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ F.card * (frozenFinset G b U).card ≤
      ((frozenFinset G b U).filter fun x => ∀ w ∈ F, x w ≠ a).card := by
  have hD : (1 : ℝ) ≤ (q : ℝ) + 1 - Δ := by
    have : (Δ : ℝ) + 1 ≤ (q : ℝ) + 1 := by exact_mod_cast hΔq
    linarith
  have hpos : (0 : ℝ) < (q : ℝ) + 1 - Δ := by linarith
  have hbase : (0 : ℝ) ≤ 1 - 1 / ((q : ℝ) + 1 - Δ) := by
    rw [sub_nonneg, div_le_one hpos]
    exact hD
  induction F using Finset.induction_on with
  | empty => simp
  | insert w F hwF ih =>
    have hwU : w ∈ U := hFU (mem_insert_self w F)
    set S := (frozenFinset G b U).filter fun x => ∀ w ∈ F, x w ≠ a with hSdef
    have hclosed : ∀ x ∈ S, ∀ c ∈ freeColors G x w, Function.update x w c ∈ S := by
      intro x hx c hc
      rw [hSdef, mem_filter] at hx ⊢
      refine ⟨update_mem_frozenFinset hx.1 hwU hc, fun w' hw' => ?_⟩
      rw [Function.update_of_ne (fun h : w' = w => hwF (h ▸ hw'))]
      exact hx.2 w' hw'
    have hA := card_filter_apply_eq_mul_le hclosed a
    have hsplit : ((frozenFinset G b U).filter fun x => ∀ w' ∈ insert w F, x w' ≠ a) =
        S.filter fun x => ¬ x w = a := by
      ext x
      simp only [hSdef, mem_filter, forall_mem_insert]
      tauto
    have hcount := card_filter_add_card_filter_not (s := S) (fun x => x w = a)
    have hdeg : (q : ℝ) + 1 - Δ ≤ ((q + 1 - G.degree w : ℕ) : ℝ) := by
      have h1 : G.degree w ≤ q + 1 := (hΔ w).trans hΔq.le
      rw [Nat.cast_sub h1]
      push_cast
      have : (G.degree w : ℝ) ≤ Δ := by exact_mod_cast hΔ w
      linarith
    have ht : ((S.filter fun x => x w = a).card : ℝ) * ((q : ℝ) + 1 - Δ) ≤ S.card := by
      have h := (Nat.cast_le (α := ℝ)).mpr hA
      rw [Nat.cast_mul] at h
      exact (mul_le_mul_of_nonneg_left hdeg (Nat.cast_nonneg _)).trans h
    have hnew : ((S.filter fun x => ¬ x w = a).card : ℝ) =
        S.card - (S.filter fun x => x w = a).card := by
      have h := congrArg (Nat.cast (R := ℝ)) hcount
      push_cast at h
      linarith
    rw [hsplit, card_insert_of_notMem hwF, pow_succ', mul_assoc, hnew]
    have hle : ((S.filter fun x => x w = a).card : ℝ) ≤ S.card / ((q : ℝ) + 1 - Δ) := by
      rw [le_div_iff₀ hpos]
      exact ht
    calc (1 - 1 / ((q : ℝ) + 1 - Δ)) *
          ((1 - 1 / ((q : ℝ) + 1 - Δ)) ^ F.card * (frozenFinset G b U).card)
        ≤ (1 - 1 / ((q : ℝ) + 1 - Δ)) * S.card :=
          mul_le_mul_of_nonneg_left (ih ((subset_insert w F).trans hFU)) hbase
      _ = S.card - S.card / ((q : ℝ) + 1 - Δ) := by ring
      _ ≤ S.card - (S.filter fun x => x w = a).card := by linarith

-- `(Δ / (Δ + 1)) ^ Δ ≥ e⁻¹`.
private theorem exp_neg_one_le_pow (Δ : ℕ) : Real.exp (-1) ≤ ((Δ : ℝ) / (Δ + 1)) ^ Δ := by
  rcases Nat.eq_zero_or_pos Δ with rfl | hΔ
  · simp only [pow_zero]
    exact Real.exp_le_one_iff.mpr (by norm_num)
  · have hΔ' : (0 : ℝ) < Δ := by exact_mod_cast hΔ
    have h1 : Real.exp (-(1 / Δ)) ≤ (Δ : ℝ) / (Δ + 1) := by
      rw [Real.exp_neg, show (Δ : ℝ) / (Δ + 1) = (1 / (Δ : ℝ) + 1)⁻¹ by field_simp; ring]
      exact inv_anti₀ (by positivity) (Real.add_one_le_exp _)
    calc Real.exp (-1) = Real.exp (-(1 / Δ)) ^ Δ := by
          rw [← Real.exp_nat_mul]
          congr 1
          field_simp
      _ ≤ ((Δ : ℝ) / (Δ + 1)) ^ Δ := pow_le_pow_left₀ (Real.exp_pos _).le h1 Δ

/-- **Freezing one more vertex of the frozen-boundary colorings.** Let $G$ be a finite simple
graph all of whose vertices have degree at most $\Delta$, color its vertices with the $Q = q + 1$
colors $0, 1, \dots, q$, let $b$ be a proper coloring of $G$, and let $v \in U$ for a set $U$ of
vertices. For a set $W$ of vertices, write $X_W$ for the set of proper colorings that agree with
$b$ at every vertex outside $W$. Then:

1. a uniformly random element of $X_U$ gives $v$ the color $b(v)$ with probability
   $|X_{U \setminus \{v\}}| / |X_U|$;
2. if $\Delta < Q$, then
   $|X_{U \setminus \{v\}}| / |X_U| \ge \frac{1}{Q}\bigl(1 - \frac{1}{Q - \Delta}\bigr)^{\Delta}$;
3. if $2\Delta < Q$, then
   $\frac{1}{Q}\bigl(1 - \frac{1}{Q - \Delta}\bigr)^{\Delta} \ge \frac{1}{eQ}$.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing
Times*, 2nd ed., American Mathematical Society (2017), read in the authors' PDF: Lemma 14.16 and
its proof (§14.4.2, p. 210), for a graph of maximal degree $\Delta$, $Q > 2\Delta$ colors and the
sets $X_k$ of proper colorings that agree with a fixed proper coloring at $v_{k+1}, \dots, v_n$,
for an enumeration $v_1, \dots, v_n$ of the vertices. The lemma states
$|X_{k-1}| / |X_k| \ge 1/(eQ)$; its proof writes the ratio as the probability of item 1 and bounds
it below by the left side of item 3. The bound of item 2 when only $\Delta < Q$ is derived here. -/
theorem glauberFrozenBoundary_freezeVertex_ratio (G : SimpleGraph V) [DecidableRel G.Adj]
    {M Δ : ℕ} (hΔ : ∀ w, G.degree w ≤ Δ) (b : G.Coloring (Fin (q + 1))) {U : Finset V} {v : V}
    (hv : v ∈ U) (e : (V → Fin (q + 1)) ≃ Fin (M + 1)) :
    let X := (G.glauberFrozenBoundary U (nonempty_of_ne_empty (ne_empty_of_mem hv)) e).2 b
    let Y := {x : V → Fin (q + 1) |
      (∀ ⦃a c⦄, G.Adj a c → x a ≠ x c) ∧ ∀ w ∉ U.erase v, x w = b w}
    (∀ hX : (Set.toFinite X).toFinset.Nonempty,
      (PMF.uniformFinset (Set.toFinite X).toFinset hX).toOuterMeasure {x | x v = b v} =
        (Y.ncard : ℝ≥0∞) / X.ncard) ∧
    (Δ < q + 1 →
      1 / ((q : ℝ) + 1) * (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ Δ ≤ (Y.ncard : ℝ) / X.ncard) ∧
    (2 * Δ < q + 1 →
      1 / (Real.exp 1 * ((q : ℝ) + 1)) ≤ 1 / ((q : ℝ) + 1) * (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ Δ) := by
  intro X Y
  set N := frozenFinset G (⇑b) U with hN
  set T := N.filter fun x => x v = b v with hT
  have hXN : X = ↑N := by
    ext x
    rw [hN, mem_coe, mem_frozenFinset]
    exact mem_glauberFrozenBoundary_iff G U _ e b x
  have hYT : Y = ↑T := by
    ext x
    simp only [Y, Set.mem_ofPred_eq, hT, hN, mem_coe, mem_filter, mem_frozenFinset, mem_erase,
      ne_eq, not_and]
    constructor
    · rintro ⟨hp, ho⟩
      exact ⟨⟨hp, fun u hu => ho u fun _ => hu⟩, ho v fun h => absurd rfl h⟩
    · rintro ⟨⟨hp, ho⟩, hv'⟩
      refine ⟨hp, fun u hu => ?_⟩
      by_cases huv : u = v
      · rw [huv]
        exact hv'
      · exact ho u (hu huv)
  have hXcard : X.ncard = N.card := by rw [hXN, Set.ncard_coe_finset]
  have hYcard : Y.ncard = T.card := by rw [hYT, Set.ncard_coe_finset]
  have hbN : (⇑b) ∈ N := by
    rw [hN, mem_frozenFinset]
    exact ⟨fun _ _ h => b.valid h, fun _ _ => rfl⟩
  refine ⟨fun hX => ?_, fun hΔq => ?_, fun h2 => ?_⟩
  · -- Item 1: the uniform law on `X_U`.
    have hSX : (Set.toFinite X).toFinset = N := by
      ext x
      rw [Set.Finite.mem_toFinset, hXN, mem_coe]
    rw [PMF.toOuterMeasure_apply_fintype]
    have hterm : ∀ x, Set.indicator {x | x v = b v} (PMF.uniformFinset _ hX) x =
        if x ∈ T then ((N.card : ℝ≥0∞))⁻¹ else 0 := by
      intro x
      classical
      simp only [Set.indicator, Set.mem_ofPred_eq, PMF.uniformFinset_apply, hSX, hT, mem_filter]
      by_cases h1 : x ∈ N <;> by_cases h2 : x v = b v <;> simp [h1, h2]
    rw [Finset.sum_congr rfl fun x _ => hterm x, Finset.sum_ite_mem, univ_inter, sum_const,
      nsmul_eq_mul, hXcard, hYcard, div_eq_mul_inv]
  · -- Item 2: the counting bound.
    have hFv : (G.neighborFinset v).filter (· ∈ U) ⊆ U := fun w hw => (mem_filter.mp hw).2
    have hFv_card : ((G.neighborFinset v).filter (· ∈ U)).card ≤ Δ :=
      (card_filter_le _ _).trans ((card_neighborFinset_eq_degree G v).le.trans (hΔ v))
    have h1 := card_avoid_ge hΔ hΔq (⇑b) (b v) _ hFv
    have hsub : (N.filter fun x => ∀ w ∈ (G.neighborFinset v).filter (· ∈ U), x w ≠ b v) ⊆
        N.filter fun x => b v ∈ freeColors G x v := by
      intro x hx
      rw [mem_filter] at hx ⊢
      refine ⟨hx.1, mem_freeColors.mpr fun w hvw hxw => ?_⟩
      by_cases hwU : w ∈ U
      · exact hx.2 w (mem_filter.mpr ⟨(mem_neighborFinset G v w).mpr hvw, hwU⟩) hxw
      · rw [(mem_frozenFinset.mp hx.1).2 w hwU] at hxw
        exact b.valid hvw hxw.symm
    have h2 := card_filter_free_le (G := G) (S := N)
      (fun x hx c hc => update_mem_frozenFinset hx hv hc) (b v)
    have hD : (1 : ℝ) ≤ (q : ℝ) + 1 - Δ := by
      have : (Δ : ℝ) + 1 ≤ (q : ℝ) + 1 := by exact_mod_cast hΔq
      linarith
    have hbase0 : (0 : ℝ) ≤ 1 - 1 / ((q : ℝ) + 1 - Δ) := by
      rw [sub_nonneg, div_le_one (by linarith)]
      exact hD
    have hbase1 : 1 - 1 / ((q : ℝ) + 1 - Δ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / ((q : ℝ) + 1 - Δ) := by
        apply div_nonneg zero_le_one
        linarith
      linarith
    have hpow : (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ Δ ≤
        (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ ((G.neighborFinset v).filter (· ∈ U)).card :=
      pow_le_pow_of_le_one hbase0 hbase1 hFv_card
    have hNpos : (0 : ℝ) < N.card := by exact_mod_cast card_pos.mpr ⟨_, hbN⟩
    have hchain : (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ Δ * N.card ≤ (T.card : ℝ) * ((q : ℝ) + 1) := by
      calc (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ Δ * N.card
          ≤ (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ ((G.neighborFinset v).filter (· ∈ U)).card * N.card :=
            mul_le_mul_of_nonneg_right hpow (Nat.cast_nonneg _)
        _ ≤ (N.filter fun x => ∀ w ∈ (G.neighborFinset v).filter (· ∈ U), x w ≠ b v).card := h1
        _ ≤ (N.filter fun x => b v ∈ freeColors G x v).card := by
            exact_mod_cast card_le_card hsub
        _ ≤ ((T.card * (q + 1) : ℕ) : ℝ) := by exact_mod_cast h2
        _ = (T.card : ℝ) * ((q : ℝ) + 1) := by push_cast; ring
    rw [hXcard, hYcard, le_div_iff₀ hNpos]
    have hQ : (0 : ℝ) < (q : ℝ) + 1 := by positivity
    calc 1 / ((q : ℝ) + 1) * (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ Δ * N.card
        = ((1 - 1 / ((q : ℝ) + 1 - Δ)) ^ Δ * N.card) / ((q : ℝ) + 1) := by ring
      _ ≤ ((T.card : ℝ) * ((q : ℝ) + 1)) / ((q : ℝ) + 1) :=
          div_le_div_of_nonneg_right hchain hQ.le
      _ = T.card := by field_simp
  · -- Item 3: `(1 - 1/(Q - Δ)) ^ Δ ≥ (Δ / (Δ + 1)) ^ Δ ≥ e⁻¹` for `2Δ < Q`.
    have hD : (Δ : ℝ) + 1 ≤ (q : ℝ) + 1 - Δ := by
      have h2' : 2 * Δ + 1 ≤ q + 1 := h2
      have : ((2 * Δ + 1 : ℕ) : ℝ) ≤ ((q + 1 : ℕ) : ℝ) := by exact_mod_cast h2'
      push_cast at this
      linarith
    have hbase : (Δ : ℝ) / (Δ + 1) ≤ 1 - 1 / ((q : ℝ) + 1 - Δ) := by
      rw [show (Δ : ℝ) / (Δ + 1) = 1 - 1 / (Δ + 1) by field_simp; ring]
      have : 1 / ((q : ℝ) + 1 - Δ) ≤ 1 / ((Δ : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hD
      linarith
    have hpow : Real.exp (-1) ≤ (1 - 1 / ((q : ℝ) + 1 - Δ)) ^ Δ :=
      (exp_neg_one_le_pow Δ).trans (pow_le_pow_left₀ (by positivity) hbase Δ)
    rw [show 1 / (Real.exp 1 * ((q : ℝ) + 1)) = 1 / ((q : ℝ) + 1) * Real.exp (-1) by
      rw [Real.exp_neg]
      field_simp]
    exact mul_le_mul_of_nonneg_left hpow (by positivity)

end SimpleGraph
