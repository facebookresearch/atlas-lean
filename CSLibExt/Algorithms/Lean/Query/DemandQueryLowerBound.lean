/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Query.BundleQuery
import MathlibExt.GameTheory.MechanismDesign.BundleRepresentation
import Mathlib.Data.Finset.Powerset
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

@[expose] public section

/-! # Value queries cannot simulate one demand query cheaply

Blumrosen and Nisan, “Combinatorial Auctions”, in *Algorithmic Game Theory* (2007), §11.5.1,
Lemma 11.23 (p. 284): simulating one demand query can require exponentially many value queries.
Exercise 11.3 (p. 298) suggests counting half-size bundles. The valuations, prices and explicit
finite lower bounds below give one proof of that separation.

Fix `m = 2k` goods with `k ≥ 1` and all item prices `2` (`twoPrices`). The base valuation
`baseVal S = 2 |S|` is normalized and monotone and every bundle has utility `0`, so every bundle
is demanded. For a nonempty hidden bundle `T`, `hiddenVal T` adds `1` at `T` only; it is still
normalized and monotone, and `T` is its unique demand (`isDemand_hiddenVal_iff`).

Let `A` be any deterministic adaptive value-query algorithm that answers the demand query at
prices `2` correctly for *every* normalized monotone valuation (`CorrectOn`). Along the actual
run of `A` against `baseVal`, a hidden bundle that is neither queried nor output agrees with the
base on the whole transcript, so the run against it returns the same output
(`Cslib.Query.BundleQuery.eval_eq_of_agree`), which is not its demand. Hence every nonempty
bundle is queried or output (`mem_queries_or_eq_eval`), in particular every `k`-bundle.

## Main results

* `choose_sub_one_le_card_queries`: the base run asks at least `choose (2k) k - 1` distinct
  bundles, hence `choose_sub_one_le_countQueries` queries.
* `two_pow_sub_one_le_card_queries`: at least `2 ^ k - 1`, via a private lemma
  `2 ^ k ≤ choose (2k) k` that injects `Fin k → Fin 2` into the `k`-bundles by choosing one
  item from each pair.
* `two_pow_sub_two_le_card_queries`: the same argument over all nonempty hidden bundles gives
  at least `2 ^ m - 2` distinct queries on `baseVal` for any `m`.
* `five_le_card_queries_four`: on four goods the six pairs force at least five queries.
* `choose_sub_one_le_card_queries_of_priced`: correctness at every price vector implies the
  central-binomial lower bound on `baseVal` at `twoPrices`, not at every price vector.

No bound for randomized or approximate algorithms is claimed.
-/

namespace Cslib.Query.BundleQuery

open Cslib MathlibExt.GameTheory.MechanismDesign

variable {m : ℕ} {V : Type} [CommRing V] [LinearOrder V] [IsStrictOrderedRing V]

/-- Normalized (`v ∅ = 0`) and monotone (`S ⊆ T → v S ≤ v T`) valuations. -/
def IsNormalizedMonotone (v : Bundle m → V) : Prop := v ∅ = 0 ∧ Monotone v

/-- `A` answers the demand query at prices `p` correctly for every normalized monotone
valuation. -/
def CorrectOn (A : FreeM (ValueQuery m V) (Bundle m)) (p : Fin m → V) : Prop :=
  ∀ v : Bundle m → V, IsNormalizedMonotone v → IsDemand v p (A.eval (valueOracle v))

/-- Every item priced at `2`. -/
def twoPrices : Fin m → V := fun _ => 2

/-- The base valuation `2 |S|`. -/
def baseVal : Bundle m → V := fun S => 2 * (S.card : V)

/-- The base valuation with `1` added at the hidden bundle `T` only. -/
def hiddenVal (T : Bundle m) : Bundle m → V := fun S => 2 * (S.card : V) + if S = T then 1 else 0

omit [LinearOrder V] [IsStrictOrderedRing V] in
theorem sum_twoPrices (S : Bundle m) : ∑ i ∈ S, (twoPrices i : V) = 2 * (S.card : V) := by
  simp [twoPrices, Finset.sum_const, nsmul_eq_mul, mul_comm]

omit [LinearOrder V] [IsStrictOrderedRing V] in
@[simp] theorem utility_baseVal (S : Bundle m) : utility (baseVal (V := V)) twoPrices S = 0 := by
  simp [utility, baseVal, sum_twoPrices]

omit [LinearOrder V] [IsStrictOrderedRing V] in
theorem utility_hiddenVal (T S : Bundle m) :
    utility (hiddenVal (V := V) T) twoPrices S = if S = T then 1 else 0 := by
  simp [utility, hiddenVal, sum_twoPrices]

omit [IsStrictOrderedRing V] in
/-- When every item costs `2`, every bundle maximizes utility for `baseVal S = 2 · |S|`. -/
theorem isDemand_baseVal (S : Bundle m) : IsDemand (baseVal (V := V)) twoPrices S := by
  intro T
  simp

/-- When every item costs `2`, the only utility maximizer for `hiddenVal T` is `T`: the
extra unit of value at `T` breaks the tie among the base utilities. -/
theorem isDemand_hiddenVal_iff (T S : Bundle m) :
    IsDemand (hiddenVal (V := V) T) twoPrices S ↔ S = T := by
  constructor
  · intro h
    by_contra hST
    have := h T
    simp [utility_hiddenVal, hST] at this
    linarith
  · rintro rfl T'
    rw [utility_hiddenVal, utility_hiddenVal]
    split_ifs <;> simp_all

theorem isNormalizedMonotone_baseVal : IsNormalizedMonotone (baseVal (m := m) (V := V)) := by
  refine ⟨by simp [baseVal], fun S T hST => ?_⟩
  have : (S.card : V) ≤ T.card := by exact_mod_cast Finset.card_le_card hST
  simp only [baseVal]
  linarith

theorem isNormalizedMonotone_hiddenVal {T : Bundle m} (hT : T.Nonempty) :
    IsNormalizedMonotone (hiddenVal (V := V) T) := by
  refine ⟨by simp [hiddenVal, (Finset.nonempty_iff_ne_empty.mp hT).symm], fun S S' hS => ?_⟩
  simp only [hiddenVal]
  rcases eq_or_ne S S' with rfl | hne
  · exact le_rfl
  · have hlt : S.card < S'.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS, hne⟩)
    have : (S.card : V) + 1 ≤ S'.card := by exact_mod_cast hlt
    split_ifs <;> linarith

/-- Suppose a deterministic value-query algorithm returns exact demand for every normalized
monotone valuation when each item costs `2`. On its run against `baseVal`, it queries every
nonempty bundle except possibly the one it returns. -/
theorem mem_queries_or_eq_eval {A : FreeM (ValueQuery m V) (Bundle m)}
    (hA : CorrectOn A twoPrices) {T : Bundle m} (hT : T.Nonempty) :
    T ∈ queries baseVal A ∨ A.eval (valueOracle baseVal) = T := by
  by_contra h
  push Not at h
  obtain ⟨hq, hout⟩ := h
  have hagree : ∀ S ∈ queries baseVal A, (baseVal S : V) = hiddenVal T S := by
    intro S hS
    have hST : S ≠ T := fun h => hq (h ▸ hS)
    simp [baseVal, hiddenVal, hST]
  have hsame := (eval_eq_of_agree A hagree).1
  have hdem := hA (hiddenVal T) (isNormalizedMonotone_hiddenVal hT)
  rw [hsame, isDemand_hiddenVal_iff] at hdem
  exact hout hdem

/-- If a deterministic value-query algorithm returns exact demand for every normalized monotone
valuation at uniform price `2`, then for any family `C` of nonempty bundles it queries at least
`|C| - 1` distinct bundles on `baseVal`. -/
theorem card_sub_one_le_card_queries {A : FreeM (ValueQuery m V) (Bundle m)}
    (hA : CorrectOn A twoPrices) (C : Finset (Bundle m))
    (hC : ∀ T ∈ C, T.Nonempty) :
    C.card - 1 ≤ (queries baseVal A).toFinset.card := by
  classical
  have hsub : C ⊆ insert (A.eval (valueOracle baseVal)) (queries baseVal A).toFinset := by
    intro T hT
    rcases mem_queries_or_eq_eval hA (hC T hT) with h | h
    · exact Finset.mem_insert_of_mem (List.mem_toFinset.mpr h)
    · exact h ▸ Finset.mem_insert_self _ _
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  omega

/-- On `2k` goods with `k ≥ 1`, a deterministic value-query algorithm that returns exact demand
for every normalized monotone valuation at uniform price `2` asks about at least
`choose (2k) k - 1` distinct bundles on `baseVal`. -/
theorem choose_sub_one_le_card_queries {k : ℕ} (hk : 1 ≤ k)
    {A : FreeM (ValueQuery (2 * k) V) (Bundle (2 * k))}
    (hA : CorrectOn A twoPrices) :
    (2 * k).choose k - 1 ≤ (queries baseVal A).toFinset.card := by
  have h := card_sub_one_le_card_queries hA (Finset.univ.powersetCard k) fun T hT => by
    rw [Finset.mem_powersetCard] at hT
    exact Finset.card_pos.mp (by omega)
  simpa [Finset.card_powersetCard] using h

/-- On `2k` goods with `k ≥ 1`, a deterministic value-query algorithm that returns exact demand
for every normalized monotone valuation at uniform price `2` makes at least `choose (2k) k - 1`
value queries on `baseVal`, counting repeated queries too. -/
theorem choose_sub_one_le_countQueries {k : ℕ} (hk : 1 ≤ k)
    {A : FreeM (ValueQuery (2 * k) V) (Bundle (2 * k))}
    (hA : CorrectOn A twoPrices) :
    (2 * k).choose k - 1 ≤ A.countQueries (valueOracle baseVal) :=
  (choose_sub_one_le_card_queries hk hA).trans
    ((List.toFinset_card_le _).trans (length_queries _ _).le)

/-- On any `m` goods, a deterministic value-query algorithm that returns exact demand for every
normalized monotone valuation at uniform price `2` queries at least `2 ^ m - 2` distinct bundles
on `baseVal`. -/
theorem two_pow_sub_two_le_card_queries {A : FreeM (ValueQuery m V) (Bundle m)}
    (hA : CorrectOn A twoPrices) :
    2 ^ m - 2 ≤ (queries baseVal A).toFinset.card := by
  have h := card_sub_one_le_card_queries hA (Finset.univ.filter fun S : Bundle m => S.Nonempty)
    fun T hT => (Finset.mem_filter.mp hT).2
  rw [BundleRepresentation.card_nonempty_bundles, Fintype.card_fin] at h
  omega

/-- Paired-item injection: choosing one item from each of the `k` pairs `{i, k + i}` gives
`2 ^ k` distinct `k`-bundles of `2k` goods. -/
private theorem two_pow_le_choose (k : ℕ) : 2 ^ k ≤ (2 * k).choose k := by
  classical
  let e : Fin 2 × Fin k ≃ Fin (2 * k) := finProdFinEquiv
  let f : (Fin k → Fin 2) → Bundle (2 * k) := fun b => Finset.univ.image fun i => e (b i, i)
  have hinj_pt : ∀ b : Fin k → Fin 2, Function.Injective fun i => e (b i, i) :=
    fun b i j h => congrArg Prod.snd (e.injective h)
  have hcard : ∀ b, (f b).card = k := fun b => by
    simp [f, Finset.card_image_of_injective _ (hinj_pt b)]
  have hmaps : ∀ b ∈ (Finset.univ : Finset (Fin k → Fin 2)),
      f b ∈ (Finset.univ : Finset (Fin (2 * k))).powersetCard k := fun b _ =>
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard b⟩
  have hinj : Set.InjOn f (Finset.univ : Finset (Fin k → Fin 2)) := by
    intro b _ c _ hbc
    funext i
    have hi : e (b i, i) ∈ f c := hbc ▸ Finset.mem_image_of_mem _ (Finset.mem_univ i)
    obtain ⟨j, -, hj⟩ := Finset.mem_image.mp hi
    have := e.injective hj
    simp only [Prod.mk.injEq] at this
    obtain ⟨h1, rfl⟩ := this
    exact h1.symm
  have := Finset.card_le_card_of_injOn f hmaps hinj
  simpa [Finset.card_powersetCard] using this

/-- On `2k` goods with `k ≥ 1`, a deterministic value-query algorithm that returns exact demand
for every normalized monotone valuation at uniform price `2` queries at least `2 ^ k - 1`
distinct bundles on `baseVal`. -/
theorem two_pow_sub_one_le_card_queries {k : ℕ} (hk : 1 ≤ k)
    {A : FreeM (ValueQuery (2 * k) V) (Bundle (2 * k))}
    (hA : CorrectOn A twoPrices) :
    2 ^ k - 1 ≤ (queries baseVal A).toFinset.card :=
  (Nat.sub_le_sub_right (two_pow_le_choose k) 1).trans (choose_sub_one_le_card_queries hk hA)

/-- On four goods, a deterministic value-query algorithm that returns exact demand for every
normalized monotone valuation at uniform price `2` queries at least five distinct bundles on
`baseVal`: at most one of the six pairs can be returned without being queried. -/
theorem five_le_card_queries_four {A : FreeM (ValueQuery (2 * 2) V) (Bundle (2 * 2))}
    (hA : CorrectOn A twoPrices) :
    5 ≤ (queries baseVal A).toFinset.card := by
  have := choose_sub_one_le_card_queries (k := 2) (by norm_num) hA
  simpa [Nat.choose] using this

/-- On `2k` goods with `k ≥ 1`, suppose a deterministic value-query algorithm takes prices as
input and returns exact demand for every normalized monotone valuation at every price vector.
On `baseVal` with each item priced at `2`, it queries at least `choose (2k) k - 1` distinct
bundles. This does not assert the same cost at other prices. -/
theorem choose_sub_one_le_card_queries_of_priced {k : ℕ} (hk : 1 ≤ k)
    {A : (Fin (2 * k) → V) → FreeM (ValueQuery (2 * k) V) (Bundle (2 * k))}
    (hA : ∀ p, CorrectOn (A p) p) :
    (2 * k).choose k - 1 ≤ (queries baseVal (A twoPrices)).toFinset.card :=
  choose_sub_one_le_card_queries hk (hA twoPrices)

end Cslib.Query.BundleQuery
