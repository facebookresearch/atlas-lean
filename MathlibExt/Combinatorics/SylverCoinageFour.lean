/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.ModEq
public import MathlibExt.Combinatorics.SylverCoinageFourOddEven
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.FrobeniusNumber
import MathlibExt.NumberTheory.TwoGeneratedNumericalSemigroup

/-!
# Unique replies and partners in Sylver Coinage after four

For an odd second generator `x ≥ 3`, symmetry of the two-generator numerical semigroup `⟨4, x⟩`
makes `{4, x}` an N-position. For `x ≥ 5`, even replies cannot win, and two odd replies in the
same residue class modulo four would contradict strategy stealing. This proves the unique response
and unique partner results of Boyers et al., *INTEGERS* 24 (2024), Article G2, Propositions 6–7
and Corollary 1.

## Main results

* `MetaMathlibExt.existsUnique_sylver_response_four_odd`: for odd `x ≥ 5`, `{4, x}` has a unique
  winning legal reply `q` (making `{4, x, q}` a P-position), and `q ≡ x - 2 [MOD 4]`.
* `MetaMathlibExt.existsUnique_sylver_four_odd_partner`: for odd `q > 3`, there is a unique odd
  `x` with `{4, x}` an N-position and `{4, x, q}` a P-position.
* `MetaMathlibExt.sylver_four_pair_existsUnique`: for odd `q > 3`, `{4, q}` is an N-position and
  there is a unique odd `x` with `{4, x}` an N-position and `{4, q, x}` a P-position.

## References

* Morgan Boyers, Natalie Burton, Jeff Rushall, James Warner and Tara Zurick, *On Winning
  Strategies in Sylver Coinage When 4 Has Been Chosen*, INTEGERS 24 (2024), Article G2,
  Propositions 6–7 and Corollary 1. https://math.colgate.edu/~integers/yg2/yg2.pdf
-/

namespace MetaMathlibExt

namespace SylverCoinage

private theorem pPosition_not_nPosition {M : Set ℕ} (hP : IsSylverPPosition M) :
    ¬ IsSylverNPosition M := by
  induction hP using IsSylverPPosition.rec
    (motive_2 := fun M _ => ¬ IsSylverPPosition M) with
  | intro h1 hm ih =>
    intro hN
    cases hN with
    | one_mem h => exact h1 h
    | move hq hp => exact ih _ hq hp
  | one_mem h1 =>
    intro hp
    cases hp with
    | intro hn _ => exact hn h1
  | move hq hp ih =>
    intro hparent
    cases hparent with
    | intro _ hm => exact ih (hm _ hq)

private theorem pPosition_of_closure_eq {M M' : Set ℕ} (hP : IsSylverPPosition M)
    (heq : AddSubmonoid.closure M = AddSubmonoid.closure M') : IsSylverPPosition M' := by
  refine IsSylverPPosition.rec
    (motive_1 := fun M _ => ∀ M', AddSubmonoid.closure M = AddSubmonoid.closure M' →
      IsSylverPPosition M')
    (motive_2 := fun M _ => ∀ M', AddSubmonoid.closure M = AddSubmonoid.closure M' →
      IsSylverNPosition M') ?_ ?_ ?_ hP M' heq
  · intro M h1 hm ih M' heq
    refine .intro ?_ ?_
    · intro h1'
      exact h1 (Nat.one_mem_closure_iff.mp
        (heq.symm ▸ AddSubmonoid.subset_closure h1'))
    · intro q hq
      have hqM : q ∈ sylverLegalMoves M := by
        change q ∉ AddSubmonoid.closure M
        rw [heq]
        exact hq
      apply ih q hqM (insert q M')
      simp only [Set.insert_eq, AddSubmonoid.closure_union, heq]
  · intro M h1 M' heq
    exact .one_mem (Nat.one_mem_closure_iff.mp (heq ▸ AddSubmonoid.subset_closure h1))
  · intro M q hq hp ih M' heq
    apply IsSylverNPosition.move (q := q)
    · change q ∉ AddSubmonoid.closure M'
      rw [← heq]
      exact hq
    · apply ih (insert q M')
      simp only [Set.insert_eq, AddSubmonoid.closure_union, heq]

private theorem closure_insert_of_mem {M : Set ℕ} {a : ℕ}
    (ha : a ∈ AddSubmonoid.closure M) :
    AddSubmonoid.closure (insert a M) = AddSubmonoid.closure M := by
  rw [Set.insert_eq, AddSubmonoid.closure_union,
    sup_eq_right.mpr ((AddSubmonoid.closure_singleton_le_iff_mem ..).mpr ha)]

private theorem closure_shift_four {S : AddSubmonoid ℕ} (h4 : 4 ∈ S) {a n : ℕ} (ha : a ∈ S)
    (hle : a ≤ n) (hmod : a % 4 = n % 4) : n ∈ S := by
  have heq : (n / 4 - a / 4) * 4 + a = n := by omega
  rw [← heq, ← smul_eq_mul]
  exact add_mem (S.nsmul_mem h4 _) ha

private theorem nPosition_four_odd {x : ℕ} (hx : 3 ≤ x) (hxo : Odd x) :
    IsSylverNPosition {4, x} := by
  have hcop : Nat.Coprime 4 x := by
    simpa using Nat.Coprime.pow_left 2 hxo.coprime_two_left
  let F := 4 * x - 4 - x
  have hF : FrobeniusNumber F {4, x} := frobeniusNumber_pair hcop (by decide) (by omega)
  apply isSylverNPosition_of_ender hF ?_ (by dsimp [F]; omega)
  intro q hq
  by_contra hne
  have hqF : q ≤ F := hF.2 hq.1
  have hr : F - q ∈ AddSubmonoid.closure ({4, x} : Set ℕ) := by
    by_contra hr
    exact hq.1 ((numericalSemigroup_two_generated_symmetric hF.1
      (frobeniusNumber_iff.mp hF).2 q hqF).mpr hr)
  have hgen : F ∈ AddSubmonoid.closure (insert q ({4, x} : Set ℕ)) := by
    simpa only [Nat.add_sub_of_le hqF] using
      add_mem (AddSubmonoid.subset_closure (Set.mem_insert q ({4, x} : Set ℕ)))
        (AddSubmonoid.closure_mono (Set.subset_insert q _) hr)
  exact (hq.2 F hF.1 (fun h => hne h.symm)) hgen

private lemma winning_response_odd {x q : ℕ} (hx : 5 ≤ x) (hxo : Odd x)
    (hq : q ∈ sylverLegalMoves {4, x}) (hP : IsSylverPPosition {4, x, q}) : Odd q := by
  rcases Nat.even_or_odd q with h | h
  · exact False.elim ((pPosition_not_nPosition hP)
      (isSylverNPosition_four_odd_even hx hxo h hq))
  · exact h

private lemma winning_response_ge_three {x q : ℕ} (hqo : Odd q)
    (hP : IsSylverPPosition {4, x, q}) : 3 ≤ q := by
  have hq1 : q ≠ 1 := by
    intro hq1
    cases hP with
    | intro h1 _ => exact h1 (by simp [hq1])
  obtain ⟨a, ha⟩ := hqo
  omega

private lemma winning_response_residue {x q : ℕ} (hx : 5 ≤ x) (hxo : Odd x)
    (hq : q ∈ sylverLegalMoves {4, x}) (hP : IsSylverPPosition {4, x, q}) :
    q ≡ x - 2 [MOD 4] := by
  have hqo := winning_response_odd hx hxo hq hP
  have hq3 := winning_response_ge_three hqo hP
  have hd : q % 4 ≠ x % 4 := by
    intro hm
    by_cases hle : x ≤ q
    · exact hq (closure_shift_four (AddSubmonoid.subset_closure (by simp))
        (AddSubmonoid.subset_closure (by simp)) hle hm.symm)
    · have hxgen : x ∈ AddSubmonoid.closure ({4, q} : Set ℕ) :=
        closure_shift_four (AddSubmonoid.subset_closure (by simp))
          (AddSubmonoid.subset_closure (by simp)) (by omega) hm
      have heq : AddSubmonoid.closure ({4, x, q} : Set ℕ) =
          AddSubmonoid.closure ({4, q} : Set ℕ) := by
        have hs : ({4, x, q} : Set ℕ) = insert x {4, q} := by
          ext t
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
          tauto
        rw [hs, closure_insert_of_mem hxgen]
      exact pPosition_not_nPosition (pPosition_of_closure_eq hP heq)
        (nPosition_four_odd hq3 hqo)
  change q % 4 = (x - 2) % 4
  obtain ⟨a, ha⟩ := hxo
  obtain ⟨b, hb⟩ := hqo
  omega

private lemma winning_response_unique_lt {x a b : ℕ}
    (ha : a ∈ sylverLegalMoves {4, x})
    (hPa : IsSylverPPosition {4, x, a}) (hPb : IsSylverPPosition {4, x, b})
    (hab : a < b) (hm : a % 4 = b % 4) : False := by
  have ha' : a ∈ sylverLegalMoves (insert b ({4, x} : Set ℕ)) := by
    apply mem_sylverLegalMoves_insert_iff.mpr
    intro k m hm' heq
    by_cases hk : k = 0
    · simp only [hk, zero_mul, zero_add] at heq
      exact ha (heq ▸ hm')
    · have : b ≤ k * b := by
        simpa using Nat.mul_le_mul_right b (Nat.one_le_iff_ne_zero.mpr hk)
      omega
  have hbgen : b ∈ AddSubmonoid.closure (insert a ({4, x} : Set ℕ)) := by
    apply closure_shift_four (AddSubmonoid.subset_closure (by simp))
      (AddSubmonoid.subset_closure (by simp)) (by omega) hm
  have hPc : IsSylverPPosition (insert a (insert b ({4, x} : Set ℕ))) := by
    apply pPosition_of_closure_eq hPa
    have hs : ({4, x, a} : Set ℕ) = insert a ({4, x} : Set ℕ) := by
      ext t
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hs, Set.insert_comm a b, closure_insert_of_mem hbgen]
  apply pPosition_not_nPosition hPb
  have hs : ({4, x, b} : Set ℕ) = insert b ({4, x} : Set ℕ) := by
    ext t
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  rw [hs]
  exact .move ha' hPc

private lemma existsUnique_response {x : ℕ} (hx : 5 ≤ x) (hxo : Odd x) :
    (∃! q, q ∈ sylverLegalMoves {4, x} ∧ IsSylverPPosition {4, x, q}) ∧
      ∀ q ∈ sylverLegalMoves {4, x}, IsSylverPPosition {4, x, q} → q ≡ x - 2 [MOD 4] := by
  have hN := nPosition_four_odd (by omega : 3 ≤ x) hxo
  have hex : ∃ q, q ∈ sylverLegalMoves {4, x} ∧ IsSylverPPosition {4, x, q} := by
    cases hN with
    | one_mem h1 => simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h1; omega
    | move hq hp =>
      refine ⟨_, hq, ?_⟩
      convert hp using 1
      ext t
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
  refine ⟨?_, fun q hq hp => winning_response_residue hx hxo hq hp⟩
  obtain ⟨a, ha, hPa⟩ := hex
  refine ⟨a, ⟨ha, hPa⟩, ?_⟩
  rintro b ⟨hb, hPb⟩
  have hm : a % 4 = b % 4 := (winning_response_residue hx hxo ha hPa).trans
    (winning_response_residue hx hxo hb hPb).symm
  rcases lt_trichotomy a b with hab | hab | hab
  · exact False.elim (winning_response_unique_lt ha hPa hPb hab hm)
  · exact hab.symm
  · exact False.elim (winning_response_unique_lt hb hPb hPa hab hm.symm)

private lemma triple_swap (x q : ℕ) : ({4, x, q} : Set ℕ) = {4, q, x} := by
  ext t
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

private lemma winning_partner_legal {q x : ℕ} (hN : IsSylverNPosition {4, q})
    (hP : IsSylverPPosition {4, x, q}) : x ∈ sylverLegalMoves {4, q} := by
  intro hgen
  have heq : AddSubmonoid.closure ({4, x, q} : Set ℕ) =
      AddSubmonoid.closure ({4, q} : Set ℕ) := by
    have hs : ({4, x, q} : Set ℕ) = insert x ({4, q} : Set ℕ) := by
      ext t
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hs, closure_insert_of_mem hgen]
  exact pPosition_not_nPosition (pPosition_of_closure_eq hP heq) hN

private lemma existsUnique_partner {q : ℕ} (hq : 3 < q) (hqo : Odd q) :
    ∃! x, Odd x ∧ IsSylverNPosition {4, x} ∧ IsSylverPPosition {4, x, q} := by
  have hN := nPosition_four_odd (by omega : 3 ≤ q) hqo
  have hq5 : 5 ≤ q := by obtain ⟨k, hk⟩ := hqo; omega
  obtain ⟨x, ⟨hxL, hxP⟩, huniq⟩ := (existsUnique_response hq5 hqo).1
  have hxo := winning_response_odd hq5 hqo hxL hxP
  have hx3 := winning_response_ge_three hxo hxP
  refine ⟨x, ⟨hxo, nPosition_four_odd hx3 hxo, ?_⟩, ?_⟩
  · rwa [triple_swap]
  · rintro y ⟨_, _, hyP⟩
    apply huniq y
    refine ⟨winning_partner_legal hN hyP, ?_⟩
    rwa [triple_swap]

private lemma pair_existsUnique {q : ℕ} (hq : 3 < q) (hqo : Odd q) :
    IsSylverNPosition {4, q} ∧
      ∃! x, Odd x ∧ IsSylverNPosition {4, x} ∧ IsSylverPPosition {4, q, x} := by
  refine ⟨nPosition_four_odd (by omega) hqo, ?_⟩
  obtain ⟨x, ⟨hxo, hxN, hxP⟩, huniq⟩ := existsUnique_partner hq hqo
  refine ⟨x, ⟨hxo, hxN, ?_⟩, ?_⟩
  · rwa [triple_swap]
  · rintro y ⟨hyo, hyN, hyP⟩
    apply huniq y
    refine ⟨hyo, hyN, ?_⟩
    rwa [triple_swap]

end SylverCoinage

@[expose] public section

/-- **Sicherman's claim on replies to 4 and an odd number.** For every odd natural number
$x \ge 5$ there is exactly one legal move $q$ of the position $\{4, x\}$ such that $\{4, x, q\}$
is a P-position, and every legal move $q$ of $\{4, x\}$ with $\{4, x, q\}$ a P-position
satisfies $q \equiv x - 2 \pmod 4$.

Source: Morgan Boyers, Natalie Burton, Jeff Rushall, James Warner and Tara Zurick, *On Winning
Strategies in Sylver Coinage When 4 Has Been Chosen*, INTEGERS 24 (2024), Article G2,
Proposition 6 (`integers-2024-G2-prop-6`). -/
public theorem existsUnique_sylver_response_four_odd {x : ℕ} (hx : 5 ≤ x) (hxo : Odd x) :
    (∃! q, q ∈ sylverLegalMoves {4, x} ∧ IsSylverPPosition {4, x, q}) ∧
      ∀ q ∈ sylverLegalMoves {4, x}, IsSylverPPosition {4, x, q} → q ≡ x - 2 [MOD 4] :=
  SylverCoinage.existsUnique_response hx hxo

/-- **Odd numbers above 3 have a unique odd partner after 4.** For every odd natural number
$q > 3$ there is exactly one odd natural number $x$ such that $\{4, x\}$ is an N-position and
$\{4, x, q\}$ is a P-position.

Source: Morgan Boyers, Natalie Burton, Jeff Rushall, James Warner and Tara Zurick, *On Winning
Strategies in Sylver Coinage When 4 Has Been Chosen*, INTEGERS 24 (2024), Article G2,
Proposition 7 (`integers-2024-G2-prop-7`). -/
public theorem existsUnique_sylver_four_odd_partner {q : ℕ} (hq : 3 < q) (hqo : Odd q) :
    ∃! x, Odd x ∧ IsSylverNPosition {4, x} ∧ IsSylverPPosition {4, x, q} :=
  SylverCoinage.existsUnique_partner hq hqo

/-- **Unique odd partner after 4.** Let $q > 3$ be an odd natural number. Then $\{4, q\}$ is an
N-position of Sylver Coinage, and there is a unique odd natural number $x_q$ such that
$\{4, x_q\}$ is an N-position and $\{4, q, x_q\}$ is a P-position.

When $q < x_q$, the pair $(q, x_q)$ is a 4-pair.

Source: Morgan Boyers, Natalie Burton, Jeff Rushall, James Warner and Tara Zurick, *On Winning
Strategies in Sylver Coinage When 4 Has Been Chosen*, INTEGERS 24 (2024), Article G2,
Corollary 1 (`integers-2024-G2-cor-1`). -/
public theorem sylver_four_pair_existsUnique {q : ℕ} (hq : 3 < q) (hqo : Odd q) :
    IsSylverNPosition {4, q} ∧
      ∃! x, Odd x ∧ IsSylverNPosition {4, x} ∧ IsSylverPPosition {4, q, x} :=
  SylverCoinage.pair_existsUnique hq hqo

end

end MetaMathlibExt
