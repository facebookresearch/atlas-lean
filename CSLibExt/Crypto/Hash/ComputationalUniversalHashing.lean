/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic

/-!
# Computational universal hashing

A collision finder sees only the security parameter and its own random bits, not the key or
any hash evaluations. The two experiments check either a returned pair or all pairs of distinct
messages in a returned batch. Validity is checked on the two witnessing messages, not on the
whole batch. The asymptotic predicates use uniform polynomial-time algorithms with polynomially
many fair bits, and the batch predicate restricts the number of returned messages as well.
Neither predicate imposes a running-time or compression condition on the hash family itself,
nor assumes an information-theoretic bound for every distinct pair.

## References

* Mihir Bellare, *New Proofs for NMAC and HMAC: Security without Collision Resistance*,
  Journal of Cryptology 28(4), 844–878 (2015), §2, p. 848, “cAU and Collision Probability”.
  The pair experiment uses Bellare's au-advantage, with a validity predicate for the domain
  and a security parameter for the asymptotic form. The batch experiment is an extension.
-/

@[expose] public section

namespace Cslib.Crypto.UniversalHashing

open Cslib.Crypto.Framework
open Cslib.Probability.PMF (uniformOfFintype)
open MetaMathlibExt.ComplexityTheory (IsPolyTime)

section Games

variable {K M Y R : Type*} [Fintype K] [Nonempty K] [Fintype R] [Nonempty R]

open Classical in
/-- **Secret-key batch collision experiment.** Draw a uniform key `k` and independent uniform
coins `r` from finite nonempty types. The output is `true` exactly when `A r` contains two
distinct valid messages with the same hash under `k`. Invalid entries do not witness a collision
but do not disqualify other entries; repetitions of the same message do not count as a pair.
There is no size cap in this experiment. -/
noncomputable def batchCollisionGame (H : K → M → Y) (valid : M → Prop)
    (A : R → List M) : PMF Bool :=
  (uniformOfFintype (K × R)).map fun (k, r) =>
    decide (∃ x ∈ A r, ∃ y ∈ A r, x ≠ y ∧ valid x ∧ valid y ∧ H k x = H k y)

/-- **Secret-key pair collision experiment.** Draw a uniform key `k` and independent uniform
coins `r` from finite nonempty types. The output is `true` exactly when the two messages returned
by `A r` are distinct, are both valid, and have equal hashes under `k`. The adversary is not
passed the key or an oracle. This is the experiment of Bellare, §2, p. 848, with validity checked
on the outputs instead of restricting the adversary's output type to the domain. -/
noncomputable def pairCollisionGame (H : K → M → Y) (valid : M → Prop)
    (A : R → M × M) : PMF Bool :=
  batchCollisionGame H valid fun r => [(A r).1, (A r).2]

open Classical in
/-- **Batch collision success as a count.** For finite nonempty key and coin types, the success
probability is the number of key–coin pairs for which some two distinct valid returned messages
have equal hashes, divided by the total number of key–coin pairs. -/
theorem winProb_batchCollisionGame (H : K → M → Y) (valid : M → Prop) (A : R → List M) :
    winProb (batchCollisionGame H valid A) =
      ((Finset.univ.filter fun kr : K × R => ∃ x ∈ A kr.2, ∃ y ∈ A kr.2,
         x ≠ y ∧ valid x ∧ valid y ∧ H kr.1 x = H kr.1 y).card : ℝ) / Fintype.card (K × R) := by
  rw [batchCollisionGame, winProb_map_uniform]
  simp only [decide_eq_true_eq]

private theorem collision_in_pair_iff (f : M → Y) (valid : M → Prop) (a b : M) :
    (∃ x ∈ [a, b], ∃ y ∈ [a, b], x ≠ y ∧ valid x ∧ valid y ∧ f x = f y) ↔
      a ≠ b ∧ valid a ∧ valid b ∧ f a = f b := by
  constructor
  · rintro ⟨x, hx, y, hy, hne, hvx, hvy, heq⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact ⟨hne, hvx, hvy, heq⟩
    · exact ⟨hne.symm, hvy, hvx, heq.symm⟩
    · exact (hne rfl).elim
  · rintro ⟨hne, hva, hvb, heq⟩
    exact ⟨a, by simp, b, by simp, hne, hva, hvb, heq⟩

open Classical in
/-- **Pair collision success as a count.** For finite nonempty key and coin types, the success
probability is the fraction of key–coin pairs for which the two returned messages are distinct,
are both valid, and have equal hashes. -/
theorem winProb_pairCollisionGame (H : K → M → Y) (valid : M → Prop) (A : R → M × M) :
    winProb (pairCollisionGame H valid A) =
      ((Finset.univ.filter fun kr : K × R => (A kr.2).1 ≠ (A kr.2).2 ∧
         valid (A kr.2).1 ∧ valid (A kr.2).2 ∧ H kr.1 (A kr.2).1 = H kr.1 (A kr.2).2).card : ℝ) /
      Fintype.card (K × R) := by
  rw [pairCollisionGame, winProb_batchCollisionGame]
  simp only [collision_in_pair_iff]

end Games

section Asymptotic

variable {K Y : ℕ → Type*} [∀ n, Fintype (K n)] [∀ n, Nonempty (K n)]

local notation "Bits" => List Bool
local notation "input" =>
  (fun (n : ℕ) {m : ℕ} (r : Fin m → Bool) => (List.replicate n true, List.ofFn r))

/-- **Computational universal hash function.** Let `H` be a keyed family on bitstrings with a
finite nonempty key type at each security parameter `n`, and let `valid n` specify its message
domain. For every polynomial `p` with natural coefficients and every uniform polynomial-time
algorithm `A` outputting a pair of bitstrings, the pair collision success probability is
negligible in `n`. The experiment gives `A` only `n` in unary (empty at zero) and `p(n)` independent
fair bits, and checks for distinct valid outputs with equal hashes under a secret uniform key.
This is the asymptotic form of Bellare's au-advantage (§2, p. 848). -/
def ComputationallyUniversal (H : (n : ℕ) → K n → Bits → Y n)
    (valid : ℕ → Bits → Prop) : Prop :=
  ∀ (p : Polynomial ℕ) (A : Bits × Bits → Bits × Bits), IsPolyTime A →
    NegligibleAdv fun n => winProb (pairCollisionGame (H n) (valid n)
      (fun r : Fin (p.eval n) → Bool => A (input n r)))

/-- **Multi-query security for computational universal hashing.** For a keyed family on bitstrings
with finite nonempty key types, every uniform polynomial-time list-output algorithm with a
polynomial fair-bit budget and a polynomial bound on its list length has negligible success
probability. The length bound must hold for every security parameter and every tape of the
prescribed length. The algorithm receives only the unary parameter (empty at zero) and its fair
bits. Under the independent secret uniform key, it wins when any two distinct valid entries have
equal hashes; an empty or singleton list cannot win. Both budgets are polynomials with natural
coefficients. -/
def MultiQuerySecure (H : (n : ℕ) → K n → Bits → Y n) (valid : ℕ → Bits → Prop) : Prop :=
  ∀ (p Q : Polynomial ℕ) (A : Bits × Bits → List Bits), IsPolyTime A →
    (∀ n (r : Fin (p.eval n) → Bool), (A (input n r)).length ≤ Q.eval n) →
    NegligibleAdv fun n => winProb (batchCollisionGame (H n) (valid n)
      (fun r : Fin (p.eval n) → Bool => A (input n r)))

/-- **Pair-game criterion for computational universality.** For a bitstring family with finite
nonempty key types, computational universality is equivalent to negligible pair-game win
probability for each polynomial coin budget and each uniform polynomial-time algorithm on the
unary parameter and the corresponding fair-bit tape. -/
theorem computationallyUniversal_iff (H : (n : ℕ) → K n → Bits → Y n)
    (valid : ℕ → Bits → Prop) : ComputationallyUniversal H valid ↔
    ∀ (p : Polynomial ℕ) (A : Bits × Bits → Bits × Bits), IsPolyTime A →
      NegligibleAdv fun n => winProb (pairCollisionGame (H n) (valid n)
        (fun r : Fin (p.eval n) → Bool => A (input n r))) :=
  Iff.rfl

/-- **Batch-game criterion for multi-query security.** For a bitstring family with finite nonempty
key types, multi-query security is equivalent to negligible batch-game win probability for each
polynomial coin budget and each uniform polynomial-time algorithm on the unary parameter and its
fair-bit tape, provided its list length on every such input is polynomially bounded. -/
theorem multiQuerySecure_iff (H : (n : ℕ) → K n → Bits → Y n) (valid : ℕ → Bits → Prop) :
    MultiQuerySecure H valid ↔
      ∀ (p : Polynomial ℕ) (A : Bits × Bits → List Bits), IsPolyTime A →
        (∃ Q : Polynomial ℕ, ∀ n (r : Fin (p.eval n) → Bool), (A (input n r)).length ≤ Q.eval n) →
        NegligibleAdv fun n => winProb (batchCollisionGame (H n) (valid n)
          (fun r : Fin (p.eval n) → Bool => A (input n r))) := by
  constructor
  · rintro h p A hA ⟨Q, hQ⟩
    exact h p Q A hA hQ
  · exact fun h p Q A hA hQ => h p A hA ⟨Q, hQ⟩

end Asymptotic

end Cslib.Crypto.UniversalHashing
