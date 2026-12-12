/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.HypergraphPlantedClique

/-! Tests for `Cslib.Complexity.HypergraphPlantedClique`: the clique vertices on a concrete
partition, the masses of the random hypergraph, the support of the planted law, the encoding of
a concrete instance, the output laws of two small randomized algorithms, the unsolvability of a
detection problem with equal laws, and parameter sequences satisfying the conjecture's
hypotheses. -/

@[expose] public section

namespace Cslib.Complexity.HypergraphPlantedCliqueTests

open Cslib.Complexity.HypergraphPlantedClique
open Filter Asymptotics MeasureTheory ProbabilityTheory
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-- The hyperedge probability `1/2`. -/
noncomputable abbrev half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩

/-- For `n = 6`, `k = 3` and `σ = (1, 0, 1)`, the clique is `{1, 2, 5}`: one vertex in each of
the blocks `{0, 1}`, `{2, 3}` and `{4, 5}`. -/
example : partiteCliqueVertices 6 3 (![1, 0, 1] : Fin 3 → Fin 2) = {1, 2, 5} := by
  decide

/-- Unfolding: the clique vertices are the numbers `i * (n / k) + σ i`. -/
example (n k : ℕ) (σ : Fin k → Fin (n / k)) (v : Fin n) :
    v ∈ partiteCliqueVertices n k σ ↔ ∃ i : Fin k, (v : ℕ) = i * (n / k) + σ i := by
  simp only [partiteCliqueVertices, Finset.mem_image, Finset.mem_univ, true_and, Fin.ext_iff,
    Fin.val_castLE, finProdFinEquiv_apply_val]
  constructor
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [← hi]; ring⟩
  · rintro ⟨i, hi⟩
    exact ⟨i, by rw [hi]; ring⟩

/-- The clique has exactly `k` vertices. -/
theorem card_partiteCliqueVertices (n k : ℕ) (σ : Fin k → Fin (n / k)) :
    (partiteCliqueVertices n k σ).card = k := by
  rw [partiteCliqueVertices, Finset.card_image_of_injective _ ?_, Finset.card_univ,
    Fintype.card_fin]
  intro i j hij
  exact congrArg Prod.fst (finProdFinEquiv.injective (Fin.castLE_injective _ hij))

/-- The `s`-element subsets of `Fin n` form a set of size `n.choose s`. -/
theorem ncard_uniform (n s : ℕ) : {e : Finset (Fin n) | e.card = s}.ncard = n.choose s := by
  have : {e : Finset (Fin n) | e.card = s} =
      ↑((Finset.univ : Finset (Fin n)).powersetCard s) := by
    ext e
    simp [Finset.mem_powersetCard]
  rw [this, Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

/-- Unfolding: a set `H` of `s`-element subsets of `Fin n` has mass
`p ^ |H| * (1 - p) ^ (n.choose s - |H|)` under the random hypergraph. -/
theorem binomialRandomHypergraph_apply (n s : ℕ) (p : unitInterval) (H : Set (Finset (Fin n)))
    (hH : H ⊆ {e | e.card = s}) :
    binomialRandomHypergraph n s p H = (unitInterval.toNNReal p : ENNReal) ^ H.ncard *
      (unitInterval.toNNReal (unitInterval.symm p) : ENNReal) ^ (n.choose s - H.ncard) := by
  rw [binomialRandomHypergraph, Measure.toPMF_apply, setBernoulli_singleton p hH (Set.toFinite _),
    Set.ncard_sdiff hH, ncard_uniform]

/-- Both `p = 1/2` and `1 - p` are `1/2`. -/
theorem toNNReal_half : (unitInterval.toNNReal half : ENNReal) = 1 / 2 ∧
    (unitInterval.toNNReal (unitInterval.symm half) : ENNReal) = 1 / 2 := by
  have h1 : unitInterval.toNNReal half = 1 / 2 := by
    ext
    simp [half]
  have h2 : unitInterval.toNNReal (unitInterval.symm half) = 1 / 2 := by
    ext
    simp [unitInterval.symm]
    norm_num
  rw [h1, h2]
  norm_num

/-- A set containing a subset of the wrong size has mass zero. -/
example : binomialRandomHypergraph 4 3 half {{0, 1}} = 0 := by
  rw [binomialRandomHypergraph, Measure.toPMF_apply]
  apply setBernoulli_singleton_of_not_subset
  intro h
  have := h (Set.mem_singleton _)
  simp at this

/-- With `p = 1/2`, the hypergraph on `Fin 4` whose only hyperedge is `{0, 1, 2}` has mass
`(1/2) ^ 4`. -/
example : binomialRandomHypergraph 4 3 half {{0, 1, 2}} = 1 / 16 := by
  have hH : ({{0, 1, 2}} : Set (Finset (Fin 4))) ⊆ {e | e.card = 3} := by
    intro e he
    rw [Set.mem_singleton_iff] at he
    subst he
    rfl
  rw [binomialRandomHypergraph_apply 4 3 half _ hH, toNNReal_half.1, toNNReal_half.2,
    Set.ncard_singleton, show Nat.choose 4 3 - 1 = 3 by decide, ← pow_add, one_div, one_div,
    ← ENNReal.inv_pow]
  norm_num

/-- If `n / k = 0`, the planted law is the null law. -/
example (s : ℕ) (p : unitInterval) :
    plantedPartiteClique 2 3 s p = binomialRandomHypergraph 2 s p := by
  simp [plantedPartiteClique]

/-- Every hypergraph in the support of the planted law contains every `s`-element subset of
`partiteCliqueVertices n k σ` for some `σ`. -/
theorem exists_subset_of_mem_support (n k s : ℕ) (p : unitInterval) (hnk : 0 < n / k)
    (H : Set (Finset (Fin n))) (hH : H ∈ (plantedPartiteClique n k s p).support) :
    ∃ σ : Fin k → Fin (n / k), ↑((partiteCliqueVertices n k σ).powersetCard s) ⊆ H := by
  simp only [plantedPartiteClique, hnk, ↓reduceDIte, PMF.mem_support_bind_iff,
    PMF.mem_support_map_iff] at hH
  obtain ⟨σ, -, G, -, rfl⟩ := hH
  exact ⟨σ, Set.subset_union_right⟩

/-- On `Fin 3` with `k = s = 3` and `p = 1/2`, the empty hypergraph has null mass `1/2` but is
outside the support of the planted law, whose clique `{0, 1, 2}` is a hyperedge. -/
example : binomialRandomHypergraph 3 3 half ∅ = 1 / 2 ∧
    (∅ : Set (Finset (Fin 3))) ∉ (plantedPartiteClique 3 3 3 half).support := by
  refine ⟨?_, fun h => ?_⟩
  · rw [binomialRandomHypergraph_apply 3 3 half ∅ (Set.empty_subset _), toNNReal_half.1,
      toNNReal_half.2, Set.ncard_empty]
    norm_num
  · obtain ⟨σ, hσ⟩ := exists_subset_of_mem_support 3 3 3 half (by norm_num) ∅ h
    have hmem : partiteCliqueVertices 3 3 σ ∈ (partiteCliqueVertices 3 3 σ).powersetCard 3 :=
      Finset.mem_powersetCard.2 ⟨subset_rfl, card_partiteCliqueVertices 3 3 σ⟩
    exact hσ hmem

/-- The encoded instance has one indicator for each `s`-element subset. -/
example (n k s : ℕ) (H : Set (Finset (Fin n))) :
    (encodeInstance n k s H).2.2.length = n.choose s := by
  simp [encodeInstance, List.length_sublistsLen]

/-- The encoding of the hypergraph on `Fin 4` whose only hyperedge is `{0, 1, 2}`, for `k = 2`
and `s = 3`: the `3`-element sublists of `(0, 1, 2, 3)` come in the order `(1, 2, 3)`,
`(0, 2, 3)`, `(0, 1, 3)`, `(0, 1, 2)`. -/
example : encodeInstance 4 2 3 {{0, 1, 2}} = (4, 2, [false, false, false, true]) := by
  have h : List.sublistsLen 3 (List.finRange 4) =
      [[1, 2, 3], [0, 2, 3], [0, 1, 3], [0, 1, 2]] := by
    decide
  simp only [encodeInstance, h, List.map_cons, List.map_nil, Set.mem_singleton_iff]
  refine Prod.ext rfl (Prod.ext rfl ?_)
  simp only [List.cons.injEq, and_true]
  exact ⟨decide_eq_false (by decide), decide_eq_false (by decide), decide_eq_false (by decide),
    decide_eq_true (by decide)⟩

/-- An algorithm that ignores its coins outputs a point mass. -/
example {α β : Type} [BitstringEncoding α] (f : α → β) (q : Polynomial ℕ) (a : α) :
    runWithCoins (fun x => f x.1) q a = PMF.pure (f a) :=
  PMF.map_const _ (f a)

/-- With one fair coin, the first coin is `true` with probability `1/2`. -/
theorem map_headD_uniformOn (m : ℕ) (hm : m = 1) :
    ((uniformOn (Set.univ : Set (Fin m → Bool))).toPMF.map
      fun r => (List.ofFn r).headD false) true = 1 / 2 := by
  subst hm
  rw [PMF.map_apply, tsum_fintype, ← (Equiv.funUnique (Fin 1) Bool).symm.sum_comp,
    Fintype.sum_bool]
  simp [Measure.toPMF_apply, uniformOn_univ]

/-- An algorithm that outputs its first coin outputs `true` with probability `1/2`. -/
example (a : ℕ) :
    runWithCoins (fun x : ℕ × List Bool => x.2.headD false) 1 a true = 1 / 2 :=
  map_headD_uniformOn _ Polynomial.eval_one

/-- A sequence of detection problems whose null and planted laws are equal is not solvable:
every test has Type I plus Type II error exactly `1`. -/
example {α : Type} [BitstringEncoding α] (P : ℕ → PMF α) :
    ¬ SolvableInRandomizedPolyTime P P := by
  rintro ⟨R, q, -, ε, hε, h⟩
  obtain ⟨t, ht⟩ := h.exists
  have hsum : ((P t).bind (runWithCoins R q) true).toReal +
      ((P t).bind (runWithCoins R q) false).toReal = 1 := by
    rw [← ENNReal.toReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    have := PMF.tsum_coe ((P t).bind (runWithCoins R q))
    rw [tsum_bool, add_comm] at this
    rw [this, ENNReal.toReal_one]
  linarith

/-- The sequences `n t = (t + 1) ^ 3` and `k t = t + 1` satisfy the hypotheses of the conjecture:
`n t → ∞`, `k t ∣ n t` and `k t = o(√(n t))`. -/
example : Tendsto (fun t : ℕ => (t + 1) ^ 3) atTop atTop ∧ (∀ t : ℕ, t + 1 ∣ (t + 1) ^ 3) ∧
    (fun t : ℕ => ((t + 1 : ℕ) : ℝ)) =o[atTop] (fun t : ℕ => √(((t + 1) ^ 3 : ℕ) : ℝ)) := by
  refine ⟨(tendsto_pow_atTop (by norm_num)).comp (tendsto_add_atTop_nat 1),
    fun t => dvd_pow_self _ (by norm_num), ?_⟩
  have hsqrt : (fun t : ℕ => √(((t + 1) ^ 3 : ℕ) : ℝ)) =
      fun t : ℕ => ((t + 1 : ℕ) : ℝ) * √((t + 1 : ℕ) : ℝ) := by
    funext t
    rw [Nat.cast_pow, pow_succ, Real.sqrt_mul (by positivity), pow_two,
      Real.sqrt_mul_self (by positivity)]
  rw [hsqrt]
  have hone : (fun t : ℕ => ((t + 1 : ℕ) : ℝ)) = fun t : ℕ => ((t + 1 : ℕ) : ℝ) * 1 := by
    funext t
    rw [mul_one]
  rw [hone]
  refine (isBigO_refl _ _).mul_isLittleO ((isLittleO_one_left_iff ℝ).2 ?_)
  have h : Tendsto (fun t : ℕ => √((t + 1 : ℕ) : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
  exact h.congr fun t => (Real.norm_of_nonneg (Real.sqrt_nonneg _)).symm

end Cslib.Complexity.HypergraphPlantedCliqueTests
