/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SylverCoinageEnder
import MathlibExt.Combinatorics.SylverCoinageLegalMoves

/-!
# Even replies in Sylver Coinage after 4 and an odd number

If `x` is odd and at least 5, any even legal reply `b` to `{4, x}` leaves an N-position.
The largest remaining gap is `x + b - 4`, and every smaller legal move eliminates it.
This uses the ender theorem rather than the source's genus count, without needing the
preliminary fact that `{4, x}` is itself an N-position.

## References

* Morgan Boyers, Natalie Burton, Jeff Rushall, James Warner and Tara Zurick,
  *On Winning Strategies in Sylver Coinage When 4 Has Been Chosen*, INTEGERS 24 (2024),
  Article G2, pp. 1–16, Proposition 5, p. 7, and Proposition 2, pp. 4–5.
  https://math.colgate.edu/~integers/yg2/yg2.pdf
* `MathlibExt.Combinatorics.SylverCoinageEnder`, `MetaMathlibExt.isSylverNPosition_of_ender`,
  for the strategy-stealing step.
-/

namespace MetaMathlibExt

/-- **Even replies to 4 and an odd number at least 5 lose.** Let $x \ge 5$ be an odd natural
number. For every even legal move $b$ of the position $\{4, x\}$, the position $\{4, x, b\}$ is
an N-position.

Source: Morgan Boyers, Natalie Burton, Jeff Rushall, James Warner and Tara Zurick, *On Winning
Strategies in Sylver Coinage When 4 Has Been Chosen*, INTEGERS 24 (2024), Article G2,
Proposition 5 (`integers-2024-G2-prop-5`). -/
public theorem isSylverNPosition_four_odd_even {x b : ℕ} (hx : 5 ≤ x) (hxo : Odd x)
    (hb : Even b) (hbL : b ∈ sylverLegalMoves {4, x}) :
    IsSylverNPosition {4, x, b} := by
  have shift {S : AddSubmonoid ℕ} (h4 : 4 ∈ S) {a n : ℕ} (ha : a ∈ S)
      (hle : a ≤ n) (hmod : a % 4 = n % 4) : n ∈ S := by
    have heq : (n / 4 - a / 4) * 4 + a = n := by omega
    rw [← heq, ← smul_eq_mul]
    exact add_mem (nsmul_mem h4 _) ha
  have hxp : x % 2 = 1 := by
    obtain ⟨u, hu⟩ := hxo
    omega
  have hbp : b % 2 = 0 := by
    obtain ⟨v, hv⟩ := hb
    omega
  have h4pair : (4 : ℕ) ∈ AddSubmonoid.closure ({4, x} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have hxpair : x ∈ AddSubmonoid.closure ({4, x} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have hbm : b % 4 = 2 := by
    by_contra h
    exact hbL (shift h4pair (zero_mem _) (Nat.zero_le b) (by omega))
  have hb_lt : b < 2 * x := by
    by_contra! h
    exact hbL (shift h4pair (show 2 * x ∈ _ by simpa only [two_mul] using add_mem hxpair hxpair)
      h (by omega))
  let F := x + b - 4
  have hF : F + 4 = x + b := by dsimp [F]; omega
  have h4 : (4 : ℕ) ∈ AddSubmonoid.closure ({4, x, b} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have hxmem : x ∈ AddSubmonoid.closure ({4, x, b} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have hbmem : b ∈ AddSubmonoid.closure ({4, x, b} : Set ℕ) :=
    AddSubmonoid.subset_closure (by simp)
  have hgap : F ∈ sylverLegalMoves ({4, x, b} : Set ℕ) := by
    rw [Set.insert_comm 4 x, SylverCoinage.mem_sylverLegalMoves_insert_iff]
    intro j m hm heq
    obtain ⟨i, k, rfl⟩ := (AddSubmonoid.mem_closure_pair 4 b m).mp hm
    simp only [smul_eq_mul] at heq
    have hkm : (k * b) % 2 = 0 := by rw [Nat.mul_mod, hbp, mul_zero, Nat.zero_mod]
    have hjm : (j * x) % 2 = j % 2 := by rw [Nat.mul_mod, hxp, mul_one, Nat.mod_mod]
    have hjlt : j < 3 := by
      by_contra! h
      have := Nat.mul_le_mul_right x h
      omega
    have hj : j = 1 := by omega
    subst j
    rw [one_mul] at heq
    cases k with
    | zero =>
      simp only [zero_mul, add_zero] at heq
      omega
    | succ k =>
      simp only [Nat.succ_mul] at heq
      omega
  have hgreat : IsGreatest (sylverLegalMoves ({4, x, b} : Set ℕ)) F := by
    refine ⟨hgap, fun n hn => ?_⟩
    by_contra! h
    apply hn
    by_cases h0 : n % 4 = 0
    · exact shift h4 (zero_mem _) (Nat.zero_le _) (by omega)
    by_cases h2 : n % 4 = 2
    · exact shift h4 hbmem (by omega) (by omega)
    by_cases hsame : n % 4 = x % 4
    · exact shift h4 hxmem (by omega) hsame.symm
    · exact shift h4 (add_mem hxmem hbmem) (by omega) (by omega)
  refine isSylverNPosition_of_ender hgreat (fun q hq => ?_) (by omega)
  obtain ⟨hqL, hqEnd⟩ := hq
  by_contra hne
  have hqle := hgreat.2 hqL
  have incl : AddSubmonoid.closure ({4, x, b} : Set ℕ) ≤
      AddSubmonoid.closure (insert q ({4, x, b} : Set ℕ)) :=
    AddSubmonoid.closure_mono (Set.subset_insert _ _)
  have hqmem : q ∈ AddSubmonoid.closure (insert q ({4, x, b} : Set ℕ)) :=
    AddSubmonoid.subset_closure (Set.mem_insert _ _)
  apply hqEnd F hgap (fun h => hne h.symm)
  have h0 : q % 4 ≠ 0 := fun h => hqL (shift h4 (zero_mem _) (Nat.zero_le _) (by omega))
  by_cases h2 : q % 4 = 2
  · have hlt : q < b := by
      by_contra! h
      exact hqL (shift h4 hbmem h (by omega))
    exact shift (incl h4) (add_mem (incl hxmem) hqmem) (by omega) (by omega)
  by_cases hsame : q % 4 = x % 4
  · have hlt : q < x := by
      by_contra! h
      exact hqL (shift h4 hxmem h hsame.symm)
    exact shift (incl h4) (add_mem hqmem (incl hbmem)) (by omega) (by omega)
  · exact shift (incl h4) hqmem hqle (by omega)

end MetaMathlibExt
