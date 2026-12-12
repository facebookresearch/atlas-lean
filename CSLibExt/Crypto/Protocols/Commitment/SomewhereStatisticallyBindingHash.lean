/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic
public import CSLibExt.Crypto.Protocols.Commitment.VectorCommitment
public import Mathlib.Data.Nat.Log

/-!
# Somewhere statistically binding hashes with local openings

A **keyed hash with local openings** over an alphabet `Γ` is given, at security parameter `n`
(written `λ` in the sources) and input length `N`, by key generation at a hidden index
`i : Fin N` (so `[N]` is `{0, …, N - 1}`), `gen n N i : PMF (K n N)`, and by one vector
commitment scheme for each key `k : K n N`,
`H n N k : VectorCommitmentScheme N Γ (C n N) (P n N)`: `(H n N k).commit x` is the digest
`H_k(x)` of `x : Fin N → Γ`; `(H n N k).prove x j` is the local opening of position `j` of `x`;
and `(H n N k).verify j u c π` accepts when `π` opens position `j` of the digest `c` to the value
`u`. Hashing, opening and verification are deterministic, as in `VectorCommitmentScheme`. In an
SSB hash, digests and openings are bit strings of lengths `ℓ n N` and `p n N`.

* `PolyBoundedInLog`: a bound `poly(λ, log N)`, with `log N` read as `⌈log₂ N⌉ = Nat.clog 2 N`.
* `OpeningCorrect`: honest local openings verify, for every key that key generation can output.
* `IndexHidingAdversary`, `indexHidingExp`, `indexHidingAdvantage`, `IndexHiding`: keys generated
  at two indices that the adversary chooses are indistinguishable for an admissible class of
  adversary families, an instance of `Framework.AsymptoticallySecure`.
  `guessAdvantage_bitGame_indexHidingExp` relates the advantage to the source's guessing form, and
  `exists_indexHidingAdversary_length_le` gives an adversary family within the length bound.
* `BindingAt`, `SomewhereStatisticallyBinding`: except with negligible probability over a key
  generated at an index `i`, no digest has two valid local openings at position `i` to different
  values. `bindingAt_iff_forall_not_positionBindingWin` relates `BindingAt` to the
  position-binding game of `CSLibExt.Crypto.Protocols.Commitment.VectorCommitment`,
  `BindingAt.eq_of_commit_eq` derives the binding of the digest itself, and
  `SomewhereStatisticallyBinding.of_forall_mem_support` derives the notion from binding for every
  key that key generation can output at the input lengths `N ≤ 2 ^ n`.
* `SomewhereStatisticallyBindingDigest`: the binding of the digest itself, for a keyed hash without
  openings; `SomewhereStatisticallyBindingDigest.of_somewhereStatisticallyBinding` derives it from
  correct openings and binding with respect to openings.
* `IsSSBHash`: somewhere statistically binding (SSB) hashes with local openings.
* `bruteForceHash`, `bruteForceHash_verify_eq_true_iff`, `isSSBHash_bruteForceHash`,
  `exists_isSSBHash_iff`: a verifier that searches all inputs needs no openings, so a key
  generation admits an SSB hash with local openings exactly when it is index hiding and admits a
  keyed hash without openings, with digests of length `poly(n, log N)`, that binds its digest
  statistically.

**Conventions.** The definitions follow Okamoto, Pietrzak, Waters and Wichs's Definitions 2.1
and 2.2, which follow Hubáček and Wichs's definition, and depart from them as follows.
* Efficiency is not modelled: the algorithms, verification included, are arbitrary functions, so
  local openings add nothing (the last item below), and the class `Admissible` of adversary
  families in `IndexHiding` is a parameter. Computational indistinguishability is the case of the
  efficient (probabilistic polynomial-time) families, which the framework does not define (see
  "What is deferred" in `CSLibExt.Crypto.Framework.Asymptotic`).
* The alphabet `Γ` is fixed. The source's Definitions 2.1 and 2.2 take the block length `s` as a
  parameter that the index-hiding attacker chooses and on which the sizes may depend; its
  fixed-block-length variants (p. 127), of which a fixed alphabet is a case, fix `s` in the
  scheme.
* Digests and openings have lengths bounded by `poly(n, log N)` at every input length; the
  source's lengths `ℓ(λ, s)` and `p(λ, s)` do not depend on the input length `L ≤ 2^λ`. For
  `N ≤ 2 ^ n`, `⌈log₂ N⌉ ≤ n`.
* Opening correctness, index hiding and binding are required at the input lengths `N ≤ 2 ^ n`, as
  in the source, whose input lengths satisfy `L ≤ 2^λ`.
* The index-hiding advantage is the distinguishing advantage `|Pr[1 | i₀] - Pr[1 | i₁]|`; the
  source's guessing advantage `|Pr[b' = b] - 1/2|` is half of it.
* The source's Definition 2.2 also asks for the binding of the digest itself (Definition 2.1),
  which its footnote 3 derives from binding with respect to openings. `BindingAt.eq_of_commit_eq`
  and `SomewhereStatisticallyBindingDigest.of_somewhereStatisticallyBinding` derive it from correct
  openings, so it is not a separate requirement here.
* Verification is an arbitrary function, so the bound on the opening length does not make
  openings local: a verifier that searches all inputs for one with the given digest needs no
  openings (`bruteForceHash`). So a key generation admits an SSB hash with local openings exactly
  when it is index hiding and admits a keyed hash without openings, with digests of length
  `poly(n, log N)`, that binds its digest statistically, the source's Definition 2.1 with these
  conventions (`exists_isSSBHash_iff`). In the source, Definition 2.1 asks for probabilistic
  polynomial-time algorithms, and its Discussion (p. 127) remarks that an SSB hash without local
  opening can be built from any private information retrieval scheme, and that the authors know of
  no generic way to equip such constructions with local openings.

Merkle trees instantiate the same `VectorCommitmentScheme` interface, with commitments in
`Option D` rather than bit strings (`MerkleVectorCommitment.scheme`, whose commitment is the
Merkle root `Cslib.Crypto.MerkleTree.root`); their position-binding advantage is bounded by a
collision-finding advantage (`MerkleVectorCommitment.positionBindingAdvantage_le`).

## References

* Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of Somewhere
  Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
  pp. 121–145, Definitions 2.1 and 2.2 (pp. 125–127), whose definition follows Hubáček and Wichs.
* Pavel Hubáček, Daniel Wichs, "On the Communication Complexity of Secure Function Evaluation
  with Long Output", ITCS (2015) (the SSB notion and its construction).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash

open Cslib.Crypto.Framework

/-- The outer measure of a set under a `PMF` is finite: it is at most `1`. -/
private theorem toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  (p.toOuterMeasure_apply s) ▸ p.tsum_coe_indicator_ne_top s

/-! ### Lengths and correctness of local openings -/

/-- **Polynomial in the security parameter and the log of the length.** A function
`f : ℕ → ℕ → ℕ` of the security parameter `n` and the input length `N` is `poly(n, log N)` when
some polynomial `q` with natural-number coefficients satisfies `f n N ≤ q(n + ⌈log₂ N⌉)` for all
`n` and `N`, where `⌈log₂ N⌉` is `Nat.clog 2 N` (which is `0` for `N ≤ 1`).

Source: derived here, as a reading of the bound `poly(λ, log N)`; Tatsuaki Okamoto, Krzysztof
Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of Somewhere Statistically Binding Hashing
and Positional Accumulators", ASIACRYPT (2015), Definitions 2.1 and 2.2, take lengths `ℓ(λ, s)`
and `p(λ, s)` that do not depend on the input length `L ≤ 2^λ`. -/
def PolyBoundedInLog (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n N, f n N ≤ q.eval (n + Nat.clog 2 N)

/-- **Correctness of local openings.** Key generation `gen n N i : PMF (K n N)` at a hidden index
`i : Fin N` and the keyed hash with local openings `H n N k` of each key `k` have correct openings
when for every security parameter `n`, input length `N ≤ 2 ^ n`, index `i`, key `k` in the
support of `gen n N i`, input `x : Fin N → Γ` and position `j : Fin N`, the honest opening of
position `j` verifies the value `x j` against the digest of `x`:
`(H n N k).verify j (x j) ((H n N k).commit x) ((H n N k).prove x j) = true`, that is,
`(H n N k).Correct`. Nothing is required at input lengths `N > 2 ^ n`.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definition 2.2 (its correctness condition for openings), whose definition follows Pavel Hubáček,
Daniel Wichs, ITCS (2015). -/
def OpeningCorrect {Γ : Type*} {K C P : ℕ → ℕ → Type*} (gen : (n N : ℕ) → Fin N → PMF (K n N))
    (H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)) : Prop :=
  ∀ n N, N ≤ 2 ^ n → ∀ (i : Fin N), ∀ k ∈ (gen n N i).support, (H n N k).Correct

/-! ### Index hiding -/

/-- **Index-hiding adversary.** At one security parameter, with keys in `K N` at input length
`N`, an adversary draws coins `r ← coins`; from them it chooses an input length `N = length r`
and two indices `indices r = (i₀, i₁)` in `Fin N`, and given a key `k : K N` it outputs the bit
`guess r k`.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definition 2.1 (its index-hiding condition), whose definition follows Pavel Hubáček, Daniel Wichs,
ITCS (2015). -/
structure IndexHidingAdversary (K : ℕ → Type*) (R : Type*) where
  /-- The distribution of the adversary's coins. -/
  coins : PMF R
  /-- The input length `N`, as a function of the coins. -/
  length : R → ℕ
  /-- The two indices `(i₀, i₁)`, as a function of the coins. -/
  indices : (r : R) → Fin (length r) × Fin (length r)
  /-- The output bit, from the coins and the key. -/
  guess : (r : R) → K (length r) → Bool

/-- **Index-hiding experiment.** For key generation `gen N i : PMF (K N)` at one security
parameter, an adversary `A` and a bit `b`: draw coins `r ← A.coins`, let `N = A.length r` and
`(i₀, i₁) = A.indices r`, draw a key `k ← gen N i_b`, where `i_b` is `i₀` for `b = false` and
`i₁` for `b = true`, and output `A.guess r k`.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definition 2.1 (its index-hiding condition), whose definition follows Pavel Hubáček, Daniel Wichs,
ITCS (2015). -/
noncomputable def indexHidingExp {K : ℕ → Type*} {R : Type*} (gen : (N : ℕ) → Fin N → PMF (K N))
    (A : IndexHidingAdversary K R) (b : Bool) : PMF Bool :=
  A.coins.bind fun r =>
    (gen (A.length r) (bif b then (A.indices r).2 else (A.indices r).1)).map (A.guess r)

/-- **Index-hiding advantage.** The advantage of an adversary `A` against key generation `gen` is
`|Pr[indexHidingExp gen A false = 1] - Pr[indexHidingExp gen A true = 1]|`
(`Framework.advantage`), the absolute difference between the probabilities that `A` outputs `1`
on a key generated at its first index `i₀` and on one generated at its second index `i₁`.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definition 2.1 (its index-hiding condition), whose definition follows Pavel Hubáček, Daniel Wichs,
ITCS (2015), in the distinguishing form. -/
noncomputable def indexHidingAdvantage {K : ℕ → Type*} {R : Type*}
    (gen : (N : ℕ) → Fin N → PMF (K N)) (A : IndexHidingAdversary K R) : ℝ :=
  advantage (indexHidingExp gen A false) (indexHidingExp gen A true)

/-- **The guessing form of the index-hiding advantage.** For the experiment that draws a uniform
bit `b`, runs `indexHidingExp gen A b` and outputs whether the adversary's bit equals `b`
(`Framework.bitGame`), the guessing advantage `|Pr[b' = b] - 1/2|` is half the index-hiding
advantage `indexHidingAdvantage gen A`.

Source: derived here; the guessing form is that of Tatsuaki Okamoto, Krzysztof Pietrzak, Brent
Waters, Daniel Wichs, "New Realizations of Somewhere Statistically Binding Hashing and Positional
Accumulators", ASIACRYPT (2015), Definition 2.1 (its index-hiding condition). -/
theorem guessAdvantage_bitGame_indexHidingExp {K : ℕ → Type*} {R : Type*}
    (gen : (N : ℕ) → Fin N → PMF (K N)) (A : IndexHidingAdversary K R) :
    guessAdvantage (bitGame (indexHidingExp gen A)) = indexHidingAdvantage gen A / 2 := by
  rw [guessAdvantage_bitGame, indexHidingAdvantage, advantage_comm]

/-- **Index hiding.** Key generation `gen n N i : PMF (K n N)` at a hidden index `i : Fin N` is
index hiding for a class `Admissible` of adversary families, with coins in `R n`, when every
admissible family `A` whose input lengths satisfy `(A n).length r ≤ 2 ^ n` for every security
parameter `n` and all coins `r` has negligible advantage `n ↦ indexHidingAdvantage (gen n) (A n)`
(`Framework.AsymptoticallySecure`). At each security parameter `n` the adversary `A n` chooses, from
its coins, an input length `N ≤ 2 ^ n` and two indices `i₀, i₁ : Fin N`, gets a key generated at
`i₀` or at `i₁`, and its advantage is the absolute difference between the probabilities that it
outputs `1` in the two cases. The source bounds instead the guessing advantage
`|Pr[b' = b] - 1/2|` of the experiment with a uniform bit `b`, which is half of it
(`guessAdvantage_bitGame_indexHidingExp`). The alphabet is fixed, so the adversary does not choose
a block length, as the source's attacker does. Computational indistinguishability is the case
where `Admissible` is the class of efficient (probabilistic polynomial-time) families; the
framework has no such class, so the class is a parameter. As in the other instances of
`Framework.AsymptoticallySecure`, the coin types are nonempty, and the notion holds vacuously when
no family is admissible.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definition 2.1 (its index-hiding condition), whose definition follows Pavel Hubáček, Daniel Wichs,
ITCS (2015). -/
@[nolint unusedArguments]
def IndexHiding {K : ℕ → ℕ → Type*} (gen : (n N : ℕ) → Fin N → PMF (K n N)) (R : ℕ → Type*)
    [∀ n, Nonempty (R n)] (Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop) :
    Prop :=
  AsymptoticallySecure (fun n A => indexHidingAdvantage (gen n) A)
    fun A => Admissible A ∧ ∀ n r, (A n).length r ≤ 2 ^ n

/-- **Index-hiding adversaries within the length bound exist.** For every key family `K` and
nonempty coin types `R n` there is a family of index-hiding adversaries `A` with
`(A n).length r ≤ 2 ^ n` for every security parameter `n` and all coins `r`: at each `n`, with a
coin value, the adversary that chooses the input length `1` and the indices `(0, 0)` and outputs
`true`.

Source: derived here. -/
theorem exists_indexHidingAdversary_length_le {K : ℕ → ℕ → Type*} {R : ℕ → Type*}
    [∀ n, Nonempty (R n)] :
    ∃ A : (n : ℕ) → IndexHidingAdversary (K n) (R n), ∀ n r, (A n).length r ≤ 2 ^ n :=
  ⟨fun _ => ⟨PMF.pure (Classical.arbitrary _), fun _ => 1, fun _ => (0, 0), fun _ _ => true⟩,
    fun _ _ => Nat.one_le_two_pow⟩

/-! ### Somewhere statistical binding -/

/-- **Binding at a position.** The keyed hash with local openings `V` of one key is binding at
position `i` when no digest has two valid local openings at position `i` to different values:
for all digests `c`, values `x, x'` and openings `π, π'`, if `V.verify i x c π = true` and
`V.verify i x' c π' = true`, then `x = x'`.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definition 2.2 (the condition on one key that no digest has valid openings at a given index to
two different values), whose definition follows Pavel Hubáček, Daniel Wichs, ITCS (2015). -/
def BindingAt {N : ℕ} {Γ C P : Type*} (V : VectorCommitmentScheme N Γ C P) (i : Fin N) : Prop :=
  ∀ (c : C) (x x' : Γ) (π π' : P), V.verify i x c π = true → V.verify i x' c π' = true → x = x'

/-- **Binding at a position and the position-binding game.** The keyed hash with local openings
`V` of one key is binding at position `i` (`BindingAt`) exactly when no output
`(c, i, (x, π), (x', π'))` at position `i` wins the position-binding game against `V`
(`PositionBindingWin`: both pairs verify at position `i` against `c`, and `x ≠ x'`).

Source: derived here. -/
theorem bindingAt_iff_forall_not_positionBindingWin {N : ℕ} {Γ C P : Type*}
    (V : VectorCommitmentScheme N Γ C P) (i : Fin N) :
    BindingAt V i ↔ ∀ (c : C) (xπ xπ' : Γ × P), ¬ PositionBindingWin V (c, i, xπ, xπ') := by
  constructor
  · rintro h c ⟨x, π⟩ ⟨x', π'⟩ ⟨h₁, h₂, hne⟩
    exact hne (h c x x' π π' h₁ h₂)
  · intro h c x x' π π' h₁ h₂
    by_contra hne
    exact h c (x, π) (x', π') ⟨h₁, h₂, hne⟩

/-- **Binding of the digest.** If the keyed hash with local openings `V` of one key has correct
openings (`V.Correct`) and is binding at position `i` (`BindingAt`), then two inputs with the same
digest agree at position `i`: `V.commit x = V.commit x'` implies `x i = x' i`.

Source: derived here; Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New
Realizations of Somewhere Statistically Binding Hashing and Positional Accumulators",
ASIACRYPT (2015), footnote 3 to Definition 2.2, note that binding with respect to openings implies
the binding of the digest of their Definition 2.1. -/
theorem BindingAt.eq_of_commit_eq {N : ℕ} {Γ C P : Type*} {V : VectorCommitmentScheme N Γ C P}
    {i : Fin N} (hb : BindingAt V i) (hc : V.Correct) {x x' : Fin N → Γ}
    (h : V.commit x = V.commit x') : x i = x' i :=
  hb (V.commit x) (x i) (x' i) (V.prove x i) (V.prove x' i) (hc x i) (by rw [h]; exact hc x' i)

/-- **Somewhere statistical binding.** Key generation `gen n N i : PMF (K n N)` at a hidden index
`i : Fin N` and the keyed hash with local openings `H n N k` of each key `k` are somewhere
statistically binding when, for all input lengths `N n ≤ 2 ^ n` and indices `i n : Fin (N n)`
chosen for each security parameter `n`, the probability that a key `k ← gen n (N n) (i n)` is not
binding at position `i n` (`BindingAt`), that is, that some digest has two valid local openings at
position `i n` to different values, is negligible in `n` (`Framework.NegligibleAdv`). The
probability of a set of keys is its outer measure under `gen n (N n) (i n)`. Nothing is required
at input lengths `N > 2 ^ n`, as the source's input lengths satisfy `L ≤ 2^λ`. The alphabet is
fixed, while the source's block length `s` is a parameter. The source calls the case of
probability `1`, where every key in the support of key generation is binding, perfectly binding.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definition 2.2 (its statistical binding condition for openings), whose definition follows Pavel
Hubáček, Daniel Wichs, ITCS (2015). -/
def SomewhereStatisticallyBinding {Γ : Type*} {K C P : ℕ → ℕ → Type*}
    (gen : (n N : ℕ) → Fin N → PMF (K n N))
    (H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)) : Prop :=
  ∀ (N : ℕ → ℕ) (i : (n : ℕ) → Fin (N n)), (∀ n, N n ≤ 2 ^ n) → NegligibleAdv fun n =>
    ((gen n (N n) (i n)).toOuterMeasure {k | ¬ BindingAt (H n (N n) k) (i n)}).toReal

/-- **Perfect binding implies somewhere statistical binding.** If for every security parameter
`n`, input length `N ≤ 2 ^ n`, index `i` and key `k` in the support of `gen n N i` the hash
`H n N k` is binding at position `i` (`BindingAt`), then `gen` and `H` are somewhere statistically
binding.

Source: derived here. -/
theorem SomewhereStatisticallyBinding.of_forall_mem_support {Γ : Type*} {K C P : ℕ → ℕ → Type*}
    {gen : (n N : ℕ) → Fin N → PMF (K n N)}
    {H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)}
    (h : ∀ n N, N ≤ 2 ^ n → ∀ (i : Fin N), ∀ k ∈ (gen n N i).support, BindingAt (H n N k) i) :
    SomewhereStatisticallyBinding gen H := fun N i hN =>
  negligibleAdv_zero.mono fun n => by
    have h0 : (gen n (N n) (i n)).toOuterMeasure {k | ¬ BindingAt (H n (N n) k) (i n)} = 0 :=
      (PMF.toOuterMeasure_apply_eq_zero_iff _ _).mpr
        (Set.disjoint_left.mpr fun k hk hk' => hk' (h n (N n) (hN n) (i n) k hk))
    simp [h0]

/-- **Somewhere statistical binding of the digest.** Key generation `gen n N i : PMF (K n N)` at a
hidden index `i : Fin N` and a keyed hash `h n N k : (Fin N → Γ) → C n N` of each key `k`, without
openings, bind the digest statistically when, for all input lengths `N n ≤ 2 ^ n` and indices
`i n : Fin (N n)` chosen for each security parameter `n`, the probability that a key
`k ← gen n (N n) (i n)` admits two inputs `x, x'` with the same digest,
`h n (N n) k x = h n (N n) k x'`, and `x (i n) ≠ x' (i n)` is negligible in `n`
(`Framework.NegligibleAdv`). The probability of a set of keys is its outer measure under
`gen n (N n) (i n)`. Nothing is required at input lengths `N > 2 ^ n`, as the source's input
lengths satisfy `L ≤ 2^λ`. The alphabet is fixed, while the source's block length `s` is a
parameter.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definition 2.1 (its statistical binding condition for digests), whose definition follows Pavel
Hubáček, Daniel Wichs, ITCS (2015). -/
def SomewhereStatisticallyBindingDigest {Γ : Type*} {K C : ℕ → ℕ → Type*}
    (gen : (n N : ℕ) → Fin N → PMF (K n N)) (h : (n N : ℕ) → K n N → (Fin N → Γ) → C n N) :
    Prop :=
  ∀ (N : ℕ → ℕ) (i : (n : ℕ) → Fin (N n)), (∀ n, N n ≤ 2 ^ n) → NegligibleAdv fun n =>
    ((gen n (N n) (i n)).toOuterMeasure
      {k | ∃ x x' : Fin (N n) → Γ, h n (N n) k x = h n (N n) k x' ∧ x (i n) ≠ x' (i n)}).toReal

/-- **Binding with respect to openings binds the digest.** If key generation `gen` and the keyed
hash with local openings `H` have correct openings (`OpeningCorrect`) and are somewhere
statistically binding (`SomewhereStatisticallyBinding`), then `gen` and the digests
`(H n N k).commit` bind the digest statistically (`SomewhereStatisticallyBindingDigest`).

Source: derived here; Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New
Realizations of Somewhere Statistically Binding Hashing and Positional Accumulators",
ASIACRYPT (2015), footnote 3 to Definition 2.2, note that binding with respect to openings implies
the binding of the digest of their Definition 2.1. -/
theorem SomewhereStatisticallyBindingDigest.of_somewhereStatisticallyBinding {Γ : Type*}
    {K C P : ℕ → ℕ → Type*} {gen : (n N : ℕ) → Fin N → PMF (K n N)}
    {H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)}
    (hc : OpeningCorrect gen H) (hb : SomewhereStatisticallyBinding gen H) :
    SomewhereStatisticallyBindingDigest gen fun n N k => (H n N k).commit := by
  intro N i hN
  refine (hb N i hN).mono fun n =>
    ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
  rintro k ⟨⟨x, x', hxx', hne⟩, hk⟩ hbind
  exact hne (hbind.eq_of_commit_eq (hc n (N n) (hN n) (i n) k hk) hxx')

/-- **Somewhere statistically binding (SSB) hash with local openings.** A keyed hash with local
openings `H n N k : VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin (p n N) → Bool)` over
the alphabet `Γ`, whose digest of `x : Fin N → Γ` is a bit string of length `ℓ n N` and whose
local openings are bit strings of length `p n N`, and key generation `gen n N i : PMF (K n N)`
at a hidden index `i : Fin N` form an SSB hash for the class `Admissible` of adversary families
with coins in `R n` when
* the digest length and the opening length are `poly(n, log N)`: `PolyBoundedInLog ℓ` and
  `PolyBoundedInLog p`, at every input length `N`;
* honest local openings verify for every generated key, at input lengths `N ≤ 2 ^ n`:
  `OpeningCorrect gen H`;
* keys generated at two indices that an admissible family chooses from its coins, together with an
  input length `N ≤ 2 ^ n`, are indistinguishable (index hiding): `IndexHiding gen R Admissible`;
* for input lengths `N ≤ 2 ^ n` and indices chosen arbitrarily at each security parameter, the
  probability that a key generated at an index `i` admits a digest with two valid local openings
  at position `i` to different values is negligible: `SomewhereStatisticallyBinding gen H`.

The alphabet is fixed, while the source's block length `s` is a parameter; local openings are
computed deterministically; and efficiency is not modelled. The source's lengths `ℓ(λ, s)` and
`p(λ, s)` do not depend on the input length `L ≤ 2^λ`, while here they may depend on `N` and are
bounded by `poly(n, log N)` at every input length. The other requirements concern the input
lengths `N ≤ 2 ^ n`, as in the source. The source's binding of the digest itself (its
Definition 2.1) is not a separate requirement: it follows from correct openings and binding with
respect to openings (`BindingAt.eq_of_commit_eq`,
`SomewhereStatisticallyBindingDigest.of_somewhereStatisticallyBinding`). Since verification is an
arbitrary function, the bound on the opening length does not make openings local in the source's
sense: a verifier that searches all inputs for one with the given digest needs no openings, so a
key generation admits an SSB hash with local openings exactly when it is index hiding and admits
a keyed hash without openings, with digests of length `poly(n, log N)`, that binds its digest
statistically, the source's Definition 2.1 with these conventions (`exists_isSSBHash_iff`,
`isSSBHash_bruteForceHash`).

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015),
Definitions 2.1 and 2.2, whose definition follows Pavel Hubáček, Daniel Wichs, ITCS (2015). -/
def IsSSBHash {Γ : Type*} {K : ℕ → ℕ → Type*} {ℓ p : ℕ → ℕ → ℕ}
    (gen : (n N : ℕ) → Fin N → PMF (K n N))
    (H : (n N : ℕ) → K n N →
      VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin (p n N) → Bool))
    (R : ℕ → Type*) [∀ n, Nonempty (R n)]
    (Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop) : Prop :=
  PolyBoundedInLog ℓ ∧ PolyBoundedInLog p ∧ OpeningCorrect gen H ∧
    IndexHiding gen R Admissible ∧ SomewhereStatisticallyBinding gen H

/-! ### Local openings and brute-force verification -/

open scoped Classical in
/-- **Brute-force verification.** For a keyed hash `h n N k : (Fin N → Γ) → (Fin (ℓ n N) → Bool)`
of each key `k`, without openings, `bruteForceHash h n N k` is the keyed hash with local openings
whose digest of `x` is `h n N k x`, whose openings are the empty bit strings (`Fin 0 → Bool`), and
whose verifier accepts the value `u` at position `j` against the digest `c` exactly when some
input `x` with `h n N k x = c` has `x j = u`.

Source: derived here. -/
noncomputable def bruteForceHash {Γ : Type*} {K : ℕ → ℕ → Type*} {ℓ : ℕ → ℕ → ℕ}
    (h : (n N : ℕ) → K n N → (Fin N → Γ) → (Fin (ℓ n N) → Bool)) (n N : ℕ) (k : K n N) :
    VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin 0 → Bool) where
  commit := h n N k
  prove _ _ := Fin.elim0
  verify j u c _ := decide (∃ x : Fin N → Γ, h n N k x = c ∧ x j = u)

/-- **The brute-force verifier.** The verifier of `bruteForceHash h n N k` accepts the value `u`
at position `j` against the digest `c`, with the empty opening `π`, exactly when some input `x`
with `h n N k x = c` has `x j = u`.

Source: derived here. -/
@[simp]
theorem bruteForceHash_verify_eq_true_iff {Γ : Type*} {K : ℕ → ℕ → Type*} {ℓ : ℕ → ℕ → ℕ}
    (h : (n N : ℕ) → K n N → (Fin N → Γ) → (Fin (ℓ n N) → Bool)) (n N : ℕ) (k : K n N)
    (j : Fin N) (u : Γ) (c : Fin (ℓ n N) → Bool) (π : Fin 0 → Bool) :
    (bruteForceHash h n N k).verify j u c π = true ↔ ∃ x : Fin N → Γ, h n N k x = c ∧ x j = u := by
  simp [bruteForceHash]

/-- **Local openings add nothing when verification is unrestricted.** Let key generation
`gen n N i : PMF (K n N)` at a hidden index `i : Fin N` be index hiding for a class `Admissible`
of adversary families with coins in `R n` (`IndexHiding`), and let a keyed hash
`h n N k : (Fin N → Γ) → (Fin (ℓ n N) → Bool)` of each key `k`, without openings, have digest
length `poly(n, log N)` (`PolyBoundedInLog ℓ`) and bind its digest statistically
(`SomewhereStatisticallyBindingDigest`). Then `gen` and `bruteForceHash h`, whose openings are
empty and whose verifier searches all inputs for one with the given digest, form an SSB hash with
local openings for `Admissible` (`IsSSBHash`), with opening length `0`.

Source: derived here, for the notions of Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters,
Daniel Wichs, "New Realizations of Somewhere Statistically Binding Hashing and Positional
Accumulators", ASIACRYPT (2015), Definitions 2.1 and 2.2. -/
theorem isSSBHash_bruteForceHash {Γ : Type*} {K : ℕ → ℕ → Type*} {ℓ : ℕ → ℕ → ℕ}
    {gen : (n N : ℕ) → Fin N → PMF (K n N)}
    {h : (n N : ℕ) → K n N → (Fin N → Γ) → (Fin (ℓ n N) → Bool)} {R : ℕ → Type*}
    [∀ n, Nonempty (R n)] {Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop}
    (hℓ : PolyBoundedInLog ℓ) (hih : IndexHiding gen R Admissible)
    (hd : SomewhereStatisticallyBindingDigest gen h) :
    IsSSBHash gen (bruteForceHash h) R Admissible := by
  refine ⟨hℓ, ⟨0, fun _ _ => Nat.zero_le _⟩, ?_, hih, ?_⟩
  · intro n N _ i k _ x j
    exact (bruteForceHash_verify_eq_true_iff _ _ _ _ _ _ _ _).mpr ⟨x, rfl, rfl⟩
  · intro N i hN
    refine (hd N i hN).mono fun n =>
      ENNReal.toReal_mono (toOuterMeasure_ne_top _ _) (PMF.toOuterMeasure_mono _ ?_)
    rintro k ⟨hk, -⟩
    rw [Set.mem_ofPred_eq] at hk ⊢
    by_contra hne
    refine hk fun c u u' π π' hu hu' => ?_
    obtain ⟨x, hxc, rfl⟩ := (bruteForceHash_verify_eq_true_iff _ _ _ _ _ _ _ _).mp hu
    obtain ⟨x', hxc', rfl⟩ := (bruteForceHash_verify_eq_true_iff _ _ _ _ _ _ _ _).mp hu'
    by_contra hxx
    exact hne ⟨x, x', hxc.trans hxc'.symm, hxx⟩

/-- **SSB hashes with and without local openings.** Key generation `gen n N i : PMF (K n N)` at a
hidden index `i : Fin N` forms an SSB hash with local openings for a class `Admissible` of
adversary families with coins in `R n`, with some digest and opening lengths `ℓ`, `p` and some
keyed hash with local openings `H` (`IsSSBHash`), exactly when `gen` is index hiding for
`Admissible` (`IndexHiding`) and some keyed hash `h n N k : (Fin N → Γ) → (Fin (ℓ n N) → Bool)`
without openings has digest length `poly(n, log N)` (`PolyBoundedInLog ℓ`) and binds its digest
statistically (`SomewhereStatisticallyBindingDigest`). Verification is an arbitrary function, as
in `bruteForceHash`.

Source: derived here, for the notions of Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters,
Daniel Wichs, "New Realizations of Somewhere Statistically Binding Hashing and Positional
Accumulators", ASIACRYPT (2015), Definitions 2.1 and 2.2. -/
theorem exists_isSSBHash_iff {Γ : Type*} {K : ℕ → ℕ → Type*}
    {gen : (n N : ℕ) → Fin N → PMF (K n N)} {R : ℕ → Type*} [∀ n, Nonempty (R n)]
    {Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop} :
    (∃ (ℓ p : ℕ → ℕ → ℕ)
        (H : (n N : ℕ) → K n N →
          VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin (p n N) → Bool)),
        IsSSBHash gen H R Admissible) ↔
      IndexHiding gen R Admissible ∧
        ∃ (ℓ : ℕ → ℕ → ℕ) (h : (n N : ℕ) → K n N → (Fin N → Γ) → (Fin (ℓ n N) → Bool)),
          PolyBoundedInLog ℓ ∧ SomewhereStatisticallyBindingDigest gen h :=
  ⟨fun ⟨ℓ, _, H, hℓ, _, hc, hih, hb⟩ =>
      ⟨hih, ℓ, fun n N k => (H n N k).commit, hℓ, .of_somewhereStatisticallyBinding hc hb⟩,
    fun ⟨hih, ℓ, h, hℓ, hd⟩ =>
      ⟨ℓ, fun _ _ => 0, bruteForceHash h, isSSBHash_bruteForceHash hℓ hih hd⟩⟩

end Cslib.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash

end
