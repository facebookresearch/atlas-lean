/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ChineseRestaurant
public import MathlibExt.Probability.ProbabilityMassFunction.Uniform
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# The size of a uniformly chosen table of the Chinese restaurant process

Run the Chinese restaurant process with parameter `θ > 0` on `n` customers
(`ChineseRestaurant.crp`) and then choose one of the occupied tables uniformly at random, not
by a size-biased pick. `uniformTableSize θ hθ n` is the law of the number of customers at that
table.

For the standard process (`θ = 1`, whose table partition has the law of the cycle partition of
a uniform random permutation), write `K_k` for the number of tables of `CRP(k)` and
`e_k = E[1 / (K_k + 1)]` (`meanInvTablesAddOne k`). Then for `1 ≤ s ≤ n`

`P(the uniformly chosen table of CRP(n) has s customers) = e_{n - s} / s`

(Freund and Siri-Jégousse 2014, Lemma 2(c) with the remark after it; Lemma 2.3 c) of the preprint
arXiv:1301.2908v2), and the probability is `0` for every other `s`.
The proof fixes the set `T` of the last `s` customers: they form one table exactly when
customer `n - s` opens a new table and the next `s - 1` customers all join it, which has
probability `(s - 1)! (n - s)! / n!` whatever the first `n - s` customers did, and then there
is one more table than among the first `n - s` customers. Exchangeability
(`ChineseRestaurant.crp_comap_perm`) transfers this to every set of `s` customers.

## Main definitions

* `ChineseRestaurant.uniformTableSize θ hθ n`: the law of the size of a uniformly chosen table.
* `ChineseRestaurant.meanInvTablesAddOne k`: `E[1 / (K_k + 1)]` for the standard process.

## Main results

* `PMF.toReal_map_apply_of_fintype`, `PMF.toReal_bind_apply_of_fintype`: the probabilities of
  `map` and `bind` on a finite type, as real numbers.
* `ChineseRestaurant.uniformTableSize_one_apply`: the law `e_{n - s} / s` for `θ = 1`.
* `ChineseRestaurant.sum_meanInvTablesAddOne_div`: `∑_{s = 1}^{n} e_{n - s} / s = 1`
  for `n ≥ 1`.

## References

* F. Freund and A. Siri-Jégousse, *Minimal clade size in the Bolthausen–Sznitman coalescent*,
  J. Appl. Probab. 51 (2014), 657–668, doi:10.1239/jap/1409932665, Lemma 2(c) and the remark
  after it (p. 662); Lemma 2.3 c) of the preprint arXiv:1301.2908v2.
* J. Pitman, *Combinatorial Stochastic Processes*, Lecture Notes in Math. 1875 (2006), ch. 3.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ENNReal

/-! ### Probabilities of `map` and `bind` on a finite type, as real numbers -/

namespace PMF

/-- The probability that the image of `p` under `f` is `b`, as a real number, is the sum of the
probabilities of the points of the finite type `α` that `f` sends to `b`. -/
theorem toReal_map_apply_of_fintype {α β : Type*} [Fintype α] [DecidableEq β] (p : PMF α)
    (f : α → β) (b : β) :
    ((p.map f) b).toReal = ∑ a, (p a).toReal * if f a = b then 1 else 0 := by
  rw [PMF.map_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦ by
    split_ifs <;> simp [PMF.apply_ne_top]]
  refine sum_congr rfl fun a _ ↦ ?_
  by_cases h : f a = b <;> simp [h, Ne.symm]

/-- The probability of `b` under `p.bind g`, as a real number, is the average over the finite type
`α`, weighted by `p`, of the probabilities of `b` under `g a`. -/
theorem toReal_bind_apply_of_fintype {α β : Type*} [Fintype α] (p : PMF α) (g : α → PMF β)
    (b : β) : ((p.bind g) b).toReal = ∑ a, (p a).toReal * ((g a) b).toReal := by
  rw [PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum fun a _ ↦
    ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
  simp_rw [ENNReal.toReal_mul]

end PMF

namespace MathlibExt.Biology.PopulationGenetics.ChineseRestaurant

/-- The law of the **size of a uniformly chosen table** of the Chinese restaurant process with
parameter `θ > 0` on `n` customers: draw the table partition from `crp θ hθ n`, then pick one of
its tables uniformly at random (`PMF.uniformFinset`) and record its number of customers. With no
customers (`n = 0`) there is no table, and the law is the point mass at `0`. -/
def uniformTableSize (θ : ℝ) (hθ : 0 < θ) (n : ℕ) : PMF ℕ :=
  (crp θ hθ n).bind fun π ↦
    if h : π.parts.Nonempty then (PMF.uniformFinset π.parts h).map Finset.card else PMF.pure 0

/-- `E[1 / (K_k + 1)]`, where `K_k` is the number of tables of the standard Chinese restaurant
process (`θ = 1`) on `k` customers. -/
def meanInvTablesAddOne (k : ℕ) : ℝ :=
  ∑ π : Finpartition (univ : Finset (Fin k)), (crp 1 one_pos k π).toReal / (#π.parts + 1)

/-! ### Expectations under `bind` and `map` -/

private lemma sum_toReal_bind {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → PMF β) (h : β → ℝ) :
    ∑ b, ((p.bind f) b).toReal * h b = ∑ a, (p a).toReal * ∑ b, ((f a) b).toReal * h b := by
  simp_rw [PMF.bind_apply, tsum_fintype]
  rw [Finset.sum_congr rfl fun b _ ↦ by
    rw [ENNReal.toReal_sum fun a _ ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ _)
      (PMF.apply_ne_top _ _)]]
  simp_rw [ENNReal.toReal_mul, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ ?_
  ring

private lemma sum_toReal_map {α β : Type*} [Fintype α] [Fintype β] (p : PMF α)
    (f : α → β) (h : β → ℝ) :
    ∑ b, ((p.map f) b).toReal * h b = ∑ a, (p a).toReal * h (f a) := by
  classical
  simp_rw [PMF.map_apply, tsum_fintype]
  rw [Finset.sum_congr rfl fun b _ ↦ by
    rw [ENNReal.toReal_sum fun a _ ↦ by split_ifs <;> simp [PMF.apply_ne_top]]]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun a _ ↦ ?_
  simp_rw [apply_ite ENNReal.toReal, ENNReal.toReal_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq' univ (f a)]
  simp

/-- One more customer: an expectation under `crp 1 (n + 1)` is the expectation under
`crp 1 n` of the seating average. -/
private lemma sum_crp_succ {n : ℕ} (h : Finpartition (univ : Finset (Fin (n + 1))) → ℝ) :
    ∑ π', (crp 1 one_pos (n + 1) π').toReal * h π' =
      ∑ π : Finpartition (univ : Finset (Fin n)), (crp 1 one_pos n π).toReal *
        ∑ c, seatWeight 1 π c * h (seat π c) := by
  change ∑ π', (((crp 1 one_pos n).bind (crpStep 1 one_pos)) π').toReal * h π' = _
  rw [sum_toReal_bind]
  refine sum_congr rfl fun π _ ↦ ?_
  congr 1
  rw [crpStep, sum_toReal_map]
  refine sum_congr rfl fun c _ ↦ ?_
  simp [seatChoice, ENNReal.toReal_ofReal (seatWeight_nonneg one_pos π c)]

/-! ### The last `s` customers -/

/-- The last `s` customers `k, …, k + s - 1` of `k + s`. -/
private def lastBlock (k s : ℕ) : Finset (Fin (k + s)) :=
  univ.filter fun i ↦ k ≤ (i : ℕ)

private lemma lastBlock_zero (k : ℕ) : lastBlock k 0 = ∅ := by
  ext i
  simp only [lastBlock, mem_filter, mem_univ, true_and, notMem_empty, iff_false, not_le]
  exact i.2

private lemma lastBlock_succ (k s : ℕ) :
    (lastBlock k (s + 1) : Finset (Fin (k + s + 1))) =
      insert (Fin.last (k + s)) ((lastBlock k s).map Fin.castSuccEmb) := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [lastBlock]
  | cast i =>
    have h1 : Fin.castSucc i ≠ Fin.last (k + s) := Fin.castSucc_ne_last i
    simp only [lastBlock, mem_filter, mem_univ, true_and, Fin.val_castSucc, mem_insert, h1,
      false_or, mem_map, Fin.castSuccEmb_apply, Fin.castSucc_inj, exists_eq_right]

private lemma card_lastBlock (k : ℕ) : ∀ s, #(lastBlock k s) = s
  | 0 => by rw [lastBlock_zero, card_empty]
  | s + 1 => by
    rw [lastBlock_succ, card_insert_of_notMem, card_map, card_lastBlock k s]
    simp [Fin.castSucc_ne_last]

private lemma lastBlock_one (k : ℕ) : (lastBlock k 1 : Finset (Fin (k + 1))) = {Fin.last k} := by
  rw [lastBlock_succ, lastBlock_zero, map_empty]
  rfl

private lemma last_notMem_map_castSucc {n : ℕ} (B : Finset (Fin n)) :
    Fin.last n ∉ B.map Fin.castSuccEmb := by
  simp [Fin.castSucc_ne_last]

/-- After a new table, the blocks are those of `π` and one more. -/
private lemma card_parts_seat_none {n : ℕ} (π : Finpartition (univ : Finset (Fin n))) :
    #(seat π none).parts = #π.parts + 1 := by
  simp only [seat, parts_newTable]
  rw [card_insert_of_notMem, card_map]
  intro h
  obtain ⟨B, -, hB⟩ := mem_map.1 h
  rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hB
  exact last_notMem_map_castSucc B (hB ▸ mem_singleton_self _)

/-- Joining a table does not change the number of tables. -/
private lemma card_parts_seat_some {n : ℕ} (π : Finpartition (univ : Finset (Fin n)))
    (B : π.parts) : #(seat π (some B)).parts = #π.parts := by
  obtain ⟨B, hB⟩ := B
  simp only [seat, parts_joinTable]
  rw [card_insert_of_notMem, card_map, card_erase_of_mem hB]
  · have := (show π.parts.Nonempty from ⟨B, hB⟩).card_pos
    omega
  · intro h
    obtain ⟨C, -, hC⟩ := mem_map.1 h
    rw [RelEmbedding.coe_toEmbedding, mapEmbedding_apply] at hC
    exact last_notMem_map_castSucc C (hC ▸ mem_insert_self _ _)

/-- A block of `seat π c` that contains the new customer is the new table or the joined table
with the new customer. -/
private lemma eq_of_last_mem_parts_seat {n : ℕ} (π : Finpartition (univ : Finset (Fin n)))
    (c : Option π.parts) {X : Finset (Fin (n + 1))} (hX : X ∈ (seat π c).parts)
    (hl : Fin.last n ∈ X) :
    match c with
    | none => X = {Fin.last n}
    | some B => X = insert (Fin.last n) (B.1.map Fin.castSuccEmb) := by
  rcases c with _ | ⟨B, hB⟩
  · simp only [seat, parts_newTable, mem_insert, mem_map] at hX
    rcases hX with rfl | ⟨C, -, rfl⟩
    · rfl
    · simp [Fin.castSucc_ne_last] at hl
  · simp only [seat, parts_joinTable, mem_insert, mem_map] at hX
    rcases hX with rfl | ⟨C, -, rfl⟩
    · rfl
    · simp [Fin.castSucc_ne_last] at hl

/-- The last customer alone is a table exactly after a new table. -/
private lemma lastBlock_one_mem_seat_iff {k : ℕ} (π : Finpartition (univ : Finset (Fin k)))
    (c : Option π.parts) : lastBlock k 1 ∈ (seat π c).parts ↔ c = none := by
  rw [lastBlock_one]
  constructor
  · intro h
    rcases c with _ | ⟨B, hB⟩
    · rfl
    · have hX := eq_of_last_mem_parts_seat π (some ⟨B, hB⟩) h (mem_singleton_self _)
      obtain ⟨x, hx⟩ := π.nonempty_of_mem_parts hB
      have hmem : Fin.castSuccEmb x ∈ ({Fin.last k} : Finset (Fin (k + 1))) := by
        rw [hX]
        exact mem_insert_of_mem (mem_map_of_mem _ hx)
      simp [Fin.castSucc_ne_last] at hmem
  · rintro rfl
    simp [seat, parts_newTable]

/-- For `s ≥ 1`, the last `s + 1` customers form a table exactly when customer `k + s` joins
the table of the last `s` customers. -/
private lemma lastBlock_succ_mem_seat_iff {k s : ℕ} (hs : 1 ≤ s)
    (π : Finpartition (univ : Finset (Fin (k + s)))) (c : Option π.parts) :
    lastBlock k (s + 1) ∈ (seat π c).parts ↔
      match c with
      | none => False
      | some B => B.1 = lastBlock k s := by
  have hlast : Fin.last (k + s) ∈ (lastBlock k (s + 1) : Finset (Fin (k + s + 1))) := by
    rw [lastBlock_succ]
    exact mem_insert_self _ _
  constructor
  · intro h
    have hX := eq_of_last_mem_parts_seat π c h hlast
    rcases c with _ | ⟨B, hB⟩
    · simp only at hX
      obtain ⟨x, hx⟩ : (lastBlock k s).Nonempty := by
        rw [← card_pos, card_lastBlock]
        omega
      have hmem : Fin.castSuccEmb x ∈ (lastBlock k (s + 1) : Finset (Fin (k + s + 1))) := by
        rw [lastBlock_succ]
        exact mem_insert_of_mem (mem_map_of_mem _ hx)
      rw [hX] at hmem
      simp [Fin.castSucc_ne_last] at hmem
    · simp only at hX ⊢
      rw [lastBlock_succ] at hX
      have := congrArg (fun X ↦ X.erase (Fin.last (k + s))) hX
      simp only [erase_insert (last_notMem_map_castSucc _)] at this
      exact (map_inj.1 this).symm
  · rcases c with _ | ⟨B, hB⟩
    · simp
    · simp only
      rintro rfl
      simp [seat, parts_joinTable, lastBlock_succ]

/-- The last `s ≥ 1` of `k + s` customers form one table with probability
`(s - 1)! k! / (k + s)!`, and then there is one more table than among the first `k`
customers: `E[1{last s form a table} / K_{k + s}] = (s - 1)! k! / (k + s)! · e_k`. -/
private lemma sum_crp_lastBlock (k : ℕ) {s : ℕ} (hs : 1 ≤ s) :
    ∑ π : Finpartition (univ : Finset (Fin (k + s))), (crp 1 one_pos (k + s) π).toReal *
        (if lastBlock k s ∈ π.parts then ((#π.parts : ℝ))⁻¹ else 0) =
      (s - 1).factorial * k.factorial / (k + s).factorial * meanInvTablesAddOne k := by
  induction s, hs using Nat.le_induction with
  | base =>
    rw [sum_crp_succ]
    have hterm : ∀ π : Finpartition (univ : Finset (Fin k)),
        ∑ c, seatWeight 1 π c * (if lastBlock k 1 ∈ (seat π c).parts then
          ((#(seat π c).parts : ℝ))⁻¹ else 0) = 1 / (k + 1) * ((#π.parts : ℝ) + 1)⁻¹ := by
      intro π
      simp_rw [lastBlock_one_mem_seat_iff]
      rw [Fintype.sum_option]
      simp [seatWeight, card_parts_seat_none]
    simp_rw [hterm, meanInvTablesAddOne, mul_sum]
    refine sum_congr rfl fun π _ ↦ ?_
    rw [Nat.factorial_succ]
    push_cast
    field_simp
    simp
  | succ s hs ih =>
    refine (sum_crp_succ (n := k + s) _).trans ?_
    have hterm : ∀ π : Finpartition (univ : Finset (Fin (k + s))),
        ∑ c, seatWeight 1 π c * (if lastBlock k (s + 1) ∈ (seat π c).parts then
          ((#(seat π c).parts : ℝ))⁻¹ else 0) =
          s / (k + s + 1) * (if lastBlock k s ∈ π.parts then ((#π.parts : ℝ))⁻¹ else 0) := by
      intro π
      have hnone : lastBlock k (s + 1) ∉ (seat π none).parts :=
        fun h ↦ (lastBlock_succ_mem_seat_iff hs π none).1 h
      have hsome : ∀ B : π.parts,
          lastBlock k (s + 1) ∈ (seat π (some B)).parts ↔ B.1 = lastBlock k s :=
        fun B ↦ lastBlock_succ_mem_seat_iff hs π (some B)
      rw [Fintype.sum_option]
      simp only [hnone, hsome, ite_false, mul_zero, zero_add, seatWeight, card_parts_seat_some]
      rw [sum_coe_sort π.parts (fun B ↦ (#B : ℝ) / ((k + s : ℕ) + 1) *
        (if B = lastBlock k s then ((#π.parts : ℝ))⁻¹ else 0))]
      simp_rw [mul_ite, mul_zero]
      rw [sum_ite_eq' π.parts (lastBlock k s)]
      split_ifs
      · rw [card_lastBlock]
        push_cast
        ring
      · ring
    simp_rw [hterm, mul_left_comm _ ((s : ℝ) / ((k : ℝ) + s + 1))]
    rw [← mul_sum, ih]
    rw [show k + (s + 1) = k + s + 1 by ring, Nat.factorial_succ (k + s),
      show s + 1 - 1 = (s - 1) + 1 by omega, Nat.factorial_succ (s - 1),
      show s - 1 + 1 = s by omega]
    push_cast
    field_simp

/-! ### Every set of customers, by exchangeability -/

/-- `E[1{T is a table} / K_n]` for a set `T` of customers of the standard process. -/
private def tableMass {n : ℕ} (T : Finset (Fin n)) : ℝ :=
  ∑ π : Finpartition (univ : Finset (Fin n)), (crp 1 one_pos n π).toReal *
    (if T ∈ π.parts then ((#π.parts : ℝ))⁻¹ else 0)

private lemma tableMass_map_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (T : Finset (Fin n)) :
    tableMass (T.map σ.toEmbedding) = tableMass T := by
  let E : Finpartition (univ : Finset (Fin n)) ≃ Finpartition (univ : Finset (Fin n)) :=
    ⟨Finpartition.comap σ.symm, Finpartition.comap σ,
      fun π ↦ by simpa using Finpartition.comap_symm_comap σ.symm π,
      fun π ↦ Finpartition.comap_symm_comap σ π⟩
  have hmem : ∀ π : Finpartition (univ : Finset (Fin n)),
      T.map σ.toEmbedding ∈ (π.comap σ.symm).parts ↔ T ∈ π.parts := by
    intro π
    rw [Finpartition.parts_comap_equiv]
    simp only [mem_map, RelEmbedding.coe_toEmbedding, mapEmbedding_apply, Equiv.symm_symm]
    constructor
    · rintro ⟨B, hB, hBT⟩
      rwa [map_inj.1 hBT] at hB
    · intro h
      exact ⟨T, h, rfl⟩
  symm
  refine Fintype.sum_equiv E _ _ fun π ↦ ?_
  change _ = (crp 1 one_pos n (π.comap σ.symm)).toReal *
    (if T.map σ.toEmbedding ∈ (π.comap σ.symm).parts then
      ((#(π.comap σ.symm).parts : ℝ))⁻¹ else 0)
  rw [crp_comap_perm, Finpartition.card_parts_comap_equiv]
  simp only [hmem]

private lemma exists_perm_map_eq {n : ℕ} {T L : Finset (Fin n)} (h : #T = #L) :
    ∃ σ : Equiv.Perm (Fin n), T.map σ.toEmbedding = L := by
  have h1 : Fintype.card {x // x ∈ T} = Fintype.card {x // x ∈ L} := by simp [h]
  have h2 : Fintype.card {x // x ∉ T} = Fintype.card {x // x ∉ L} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl]
    simp [h]
  let σ : Equiv.Perm (Fin n) :=
    (Fintype.equivOfCardEq h1).subtypeCongr (Fintype.equivOfCardEq h2)
  have hσ : ∀ x, σ x ∈ L ↔ x ∈ T := by
    intro x
    by_cases hx : x ∈ T
    · simp [σ, Equiv.subtypeCongr, hx]
    · simpa [σ, Equiv.subtypeCongr, hx] using ((Fintype.equivOfCardEq h2) ⟨x, hx⟩).2
  refine ⟨σ, ?_⟩
  ext y
  rw [mem_map_equiv, ← hσ, Equiv.apply_symm_apply]

private lemma tableMass_of_card {k s : ℕ} (hs : 1 ≤ s) {T : Finset (Fin (k + s))}
    (hT : #T = s) :
    tableMass T = (s - 1).factorial * k.factorial / (k + s).factorial *
      meanInvTablesAddOne k := by
  obtain ⟨σ, hσ⟩ := exists_perm_map_eq (hT.trans (card_lastBlock k s).symm)
  rw [← tableMass_map_perm σ, hσ]
  exact sum_crp_lastBlock k hs

/-! ### The law of the size of a uniformly chosen table -/

/-- The size law as a sum over sets of customers. -/
private lemma uniformTableSize_one_toReal_eq_sum {n : ℕ} (hn : 1 ≤ n) (s : ℕ) :
    (uniformTableSize 1 one_pos n s).toReal =
      ∑ T : Finset (Fin n), if #T = s then tableMass T else 0 := by
  have hne : ∀ π : Finpartition (univ : Finset (Fin n)), π.parts.Nonempty := fun π ↦
    π.parts_nonempty (univ_nonempty_iff.2 ⟨⟨0, hn⟩⟩).ne_empty
  rw [uniformTableSize, PMF.toReal_bind_apply_of_fintype]
  classical
  simp_rw [dite_eq_left (hne _), PMF.toReal_map_apply_of_fintype, PMF.uniformFinset_apply,
    tableMass]
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T _ ↦ ?_
  split_ifs with hT
  · refine sum_congr rfl fun π _ ↦ ?_
    by_cases hTπ : T ∈ π.parts <;> simp [hTπ]
  · refine sum_eq_zero fun π _ ↦ ?_
    simp

/-- **Size of a uniformly chosen table of the standard Chinese restaurant process**
(Freund–Siri-Jégousse 2014, Lemma 2(c) and the remark after it; preprint Lemma 2.3 c)): for
`1 ≤ s ≤ n`, the probability that a uniformly chosen table of `CRP(n)` (`θ = 1`) has `s` customers
is `E[1 / (K_{n - s} + 1)] / s`, where `K_k` is the number of tables of `CRP(k)`. -/
theorem uniformTableSize_one_apply {n s : ℕ} (hs : 1 ≤ s) (hsn : s ≤ n) :
    (uniformTableSize 1 one_pos n s).toReal = meanInvTablesAddOne (n - s) / s := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + s := ⟨n - s, by omega⟩
  rw [uniformTableSize_one_toReal_eq_sum (by omega), Nat.add_sub_cancel]
  have hT : ∀ T : Finset (Fin (k + s)), (if #T = s then tableMass T else 0) =
      if #T = s then (s - 1).factorial * k.factorial / (k + s).factorial *
        meanInvTablesAddOne k else 0 := by
    intro T
    split_ifs with hT
    · exact tableMass_of_card hs hT
    · rfl
  have hcard : #(univ.filter fun T : Finset (Fin (k + s)) ↦ #T = s) = (k + s).choose s := by
    rw [← powerset_univ, ← powersetCard_eq_filter, card_powersetCard, card_univ,
      Fintype.card_fin]
  rw [sum_congr rfl fun T _ ↦ hT T, ← sum_filter, sum_const, hcard, nsmul_eq_mul]
  have hc : ((k + s).choose s : ℝ) * s.factorial * k.factorial = (k + s).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show s ≤ k + s by omega)
    rw [Nat.add_sub_cancel] at this
    exact_mod_cast this
  have hs' : (s : ℝ) * (s - 1).factorial = s.factorial := by
    have := Nat.mul_factorial_pred (show s ≠ 0 by omega)
    exact_mod_cast this
  have hf : ((k + s).factorial : ℝ) ≠ 0 := by positivity
  have hs0 : (s : ℝ) ≠ 0 := by exact_mod_cast (show s ≠ 0 by omega)
  field_simp
  rw [← hc, ← hs']
  ring

/-- No uniformly chosen table is empty or has more than `n` customers. -/
theorem uniformTableSize_one_apply_eq_zero {n s : ℕ} (hn : 1 ≤ n) (hs : s = 0 ∨ n < s) :
    uniformTableSize 1 one_pos n s = 0 := by
  have h := uniformTableSize_one_toReal_eq_sum hn s
  rw [sum_eq_zero fun T _ ↦ ?_] at h
  · exact (ENNReal.toReal_eq_zero_iff _).1 h |>.resolve_right (PMF.apply_ne_top _ _)
  · split_ifs with hT
    · rcases hs with rfl | hs
      · rw [card_eq_zero] at hT
        subst hT
        refine sum_eq_zero fun π _ ↦ ?_
        simp [π.empty_notMem_parts]
      · have := card_le_univ T
        simp only [Fintype.card_fin] at this
        omega
    · rfl

/-- **Normalisation**: `∑_{s = 1}^{n} E[1 / (K_{n - s} + 1)] / s = 1` for `n ≥ 1`, the total
mass of the size law of a uniformly chosen table. -/
theorem sum_meanInvTablesAddOne_div {n : ℕ} (hn : 1 ≤ n) :
    ∑ s ∈ Icc 1 n, meanInvTablesAddOne (n - s) / s = 1 := by
  have htsum := (uniformTableSize 1 one_pos n).tsum_coe
  rw [tsum_eq_sum (s := Icc 1 n) fun s hs ↦ uniformTableSize_one_apply_eq_zero hn (by
    simp only [mem_Icc, not_and_or, not_le] at hs
    omega)] at htsum
  have := congrArg ENNReal.toReal htsum
  rw [ENNReal.toReal_sum fun _ _ ↦ PMF.apply_ne_top _ _, ENNReal.toReal_one] at this
  rw [← this]
  refine sum_congr rfl fun s hs ↦ ?_
  rw [mem_Icc] at hs
  rw [uniformTableSize_one_apply hs.1 hs.2]

end MathlibExt.Biology.PopulationGenetics.ChineseRestaurant
