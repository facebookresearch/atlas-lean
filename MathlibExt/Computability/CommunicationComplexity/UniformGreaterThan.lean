/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.GreaterThan
public import MathlibExt.Computability.CommunicationComplexity.Discrepancy

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Protocol Discrepancy Finset

private abbrev Word (n : ℕ) := Fin (2 ^ n)

private def splitWord (k r : ℕ) : Word (k + r) ≃ Word k × Word r :=
  (finCongr (pow_add 2 k r)).trans finProdFinEquiv.symm

private theorem prefix_le {k r : ℕ} {x y : Word (k + r)} (h : x ≤ y) :
    ((splitWord k r) x).1 ≤ ((splitWord k r) y).1 := Nat.div_le_div_right h

private theorem comparePrefixes (k r : ℕ) : ∃ p : Protocol (Word (k + r)) (Word (k + r)),
    p.depth ≤ k + 1 ∧ uniformError p (fun x y => decide (y < x)) ≤ 1 / (2 : ℝ) ^ k ∧
    (r = 0 → p.Computes (fun x y => decide (y < x))) := by
  classical
  let hi (x : Word (k + r)) := (splitWord k r x).1
  let p : Protocol (Word (k + r)) (Word (k + r)) := aliceSends k (fun x => greaterThanBits (hi x))
    fun m => bob (fun y => decide (∃ u : Word k, greaterThanBits u = m ∧ hi y < u))
      (output false) (output true)
  have ev (x y) : p.eval x y = decide (hi y < hi x) := by
    have iff : (∃ u : Word k, greaterThanBits u = greaterThanBits (hi x) ∧ hi y < u) ↔
        hi y < hi x := ⟨fun ⟨_, he, h⟩ => greaterThanBits_injective k he ▸ h,
      fun h => ⟨_, rfl, h⟩⟩
    simp [p, eval_aliceSends, Protocol.eval, iff]
  have noError (x y) (ne : hi x ≠ hi y) : p.eval x y = decide (y < x) := by
    rw [ev]
    congr 1
    apply propext
    constructor
    · exact fun h => lt_of_not_ge (fun h' => h.not_ge (prefix_le h'))
    · exact fun h => lt_of_le_of_ne (prefix_le h.le) ne.symm
  refine ⟨p, depth_aliceSends_le _ _ _ (fun _ => by simp [Protocol.depth]), ?_, ?_⟩
  · let input := Word (k + r) × Word (k + r)
    let tie (z : input) : ℝ := if hi z.1 = hi z.2 then 1 else 0
    have le : (∑ z : input, if p.eval z.1 z.2 = decide (z.2 < z.1) then (0 : ℝ) else 1) ≤
        ∑ z, tie z := by
      apply sum_le_sum
      intro z _
      by_cases h : hi z.1 = hi z.2
      · simp only [tie, h, ite_true]; split <;> norm_num
      · simp [tie, h, noError _ _ h]
    let e := (splitWord k r).prodCongr (splitWord k r)
    have count : (∑ z, tie z) = (2 : ℝ) ^ k * (2 ^ r)^2 := by
      rw [Fintype.sum_equiv e tie (fun z => if z.1.1 = z.2.1 then (1 : ℝ) else 0)
        (fun _ => rfl)]
      simp only [Fintype.sum_prod_type]
      have inner (x u : Word k) : (∑ _ : Word r, if x = u then (1 : ℝ) else 0) =
          if x = u then (2 : ℝ) ^ r else 0 := by split_ifs <;> simp_all [Word]
      simp_rw [inner]
      simp [Word, sq]
    rw [count] at le
    unfold uniformError
    have hN : 0 < (Fintype.card (Word (k+r) × Word (k+r)) : ℝ) := by
      simp [Word, Fintype.card_prod]
    apply (div_le_iff₀ hN).mpr
    refine le.trans (le_of_eq ?_)
    simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat,
      pow_add]
    field_simp
  · rintro rfl x y
    rw [ev]
    change decide (y.val / 2 ^ 0 < x.val / 2 ^ 0) = decide (y.val < x.val)
    simp

/-- **Uniform-input greater-than.** For independent uniform unsigned $n$-bit inputs and any
precision $k\ge0$, there is a
protocol for strict greater-than using at most $k+1$ communicated bits with probability of error
at most $2^{-k}$. The announced answer counts as a bit.

Source: Rao and Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
early draft dated 2016-02-22, Chapter 3, Exercise 3.3, p. 52, asks for a logarithmic bound in
the reciprocal of the error under independent uniform inputs. The constants here are explicit. -/
theorem exists_uniform_greaterThan_protocol (n k : ℕ) : ∃ p : Protocol (Fin (2 ^ n)) (Fin (2 ^ n)),
    p.depth ≤ k + 1 ∧ uniformError p (fun x y => decide (y < x)) ≤ 1 / (2 : ℝ) ^ k := by
  by_cases h : k ≤ n
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨p, hd, he, -⟩ := comparePrefixes k r
    exact ⟨p, hd, he⟩
  · obtain ⟨p, hd, -, hc⟩ := comparePrefixes n 0
    refine ⟨p, by omega, ?_⟩
    have exactOn := hc rfl
    simp [uniformError, exactOn _ _]

end MathlibExt.Computability.CommunicationComplexity
