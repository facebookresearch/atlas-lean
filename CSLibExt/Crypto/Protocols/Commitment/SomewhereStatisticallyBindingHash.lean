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
and 2.2, which by their Section 2 follow Hubáček and Wichs's definition, and depart from them as
follows.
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
  pp. 121–145, read in Springer's published version: Definitions 2.1 and 2.2 (pp. 125–127), with
  footnote 3 (p. 126), the fixed-parameter variants and the Discussion (p. 127). Its Section 2
  (p. 125) says that its definition follows that of Pavel Hubáček and Daniel Wichs, ITCS (2015),
  who introduced SSB hashes (its Section 1, p. 122).
-/

@[expose] public section

namespace Cslib.Crypto.Protocols.Commitment.SomewhereStatisticallyBindingHash

open Cslib.Crypto.Framework

/-- The outer measure of a set under a `PMF` is finite: it is at most `1`. -/
private theorem toOuterMeasure_ne_top {α : Type*} (p : PMF α) (s : Set α) :
    p.toOuterMeasure s ≠ ⊤ :=
  (p.toOuterMeasure_apply s) ▸ p.tsum_coe_indicator_ne_top s

/-! ### Lengths and correctness of local openings -/

/-- **Polynomial in the security parameter and the log of the length.** A function $f(n, N)$, with
natural-number values, of the security parameter $n$ and the input length $N$ is
$\mathrm{poly}(n, \log N)$ when some polynomial $q$ with natural-number coefficients satisfies
$f(n, N) \le q(n + \lceil \log_2 N \rceil)$ for all $n$ and $N$, where $\lceil \log_2 N \rceil$ is
read as $0$ for $N \le 1$.

Source: derived here, as a reading of the bound $\mathrm{poly}(\lambda, \log N)$; Tatsuaki Okamoto,
Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of Somewhere Statistically Binding
Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452, pp. 121–145, read in Springer's
published version, Definitions 2.1 and 2.2 (pp. 125–126), take lengths $\ell(\lambda, s)$ and
$p(\lambda, s)$ that do not depend on the input length $L \le 2^\lambda$. -/
def PolyBoundedInLog (f : ℕ → ℕ → ℕ) : Prop :=
  ∃ q : Polynomial ℕ, ∀ n N, f n N ≤ q.eval (n + Nat.clog 2 N)

/-- **Correctness of local openings.** Key generation gives, for a security parameter $n$, an input
length $N$ and a hidden index $i \in \{0, \dots, N - 1\}$, a distribution $\mathrm{Gen}_{n,N}(i)$ on
keys, and each key $k$ gives a keyed hash with local openings over the alphabet $\Gamma$: a digest
$H_k(x)$ of each input $x \in \Gamma^N$, an opening $\mathrm{Open}_k(x, j)$ of each position $j$,
and a verifier that accepts or rejects a value $u \in \Gamma$ at a position $j$ against a digest $c$
with an opening $\pi$. They have correct openings when for every $n$, every $N \le 2^n$, every index
$i$, every key $k$ that $\mathrm{Gen}_{n,N}(i)$ outputs with positive probability, every input $x$
and every position $j$, the verifier of $k$ accepts the value $x_j$ at position $j$ against the
digest $H_k(x)$ with the opening $\mathrm{Open}_k(x, j)$. Nothing is required at input lengths
$N > 2^n$.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definition 2.2, p. 126 (its correctness condition
for openings); its Section 2 (p. 125) says that this definition follows that of Pavel Hubáček and
Daniel Wichs, ITCS (2015). -/
def OpeningCorrect {Γ : Type*} {K C P : ℕ → ℕ → Type*} (gen : (n N : ℕ) → Fin N → PMF (K n N))
    (H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)) : Prop :=
  ∀ n N, N ≤ 2 ^ n → ∀ (i : Fin N), ∀ k ∈ (gen n N i).support, (H n N k).Correct

/-! ### Index hiding -/

/-- **Index-hiding adversary.** At one security parameter, with a set of keys for each input length
$N$, an adversary draws coins $r$ from a distribution; from them it chooses an input length $N(r)$
and two indices $i_0(r), i_1(r) \in \{0, \dots, N(r) - 1\}$, and given a key $k$ for that input
length it outputs a bit $b'(r, k)$.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definition 2.1, p. 126 (its index-hiding game);
its Section 2 (p. 125) says that this definition follows that of Pavel Hubáček and Daniel Wichs,
ITCS (2015). -/
structure IndexHidingAdversary (K : ℕ → Type*) (R : Type*) where
  /-- The distribution of the adversary's coins. -/
  coins : PMF R
  /-- The input length $N$, as a function of the coins. -/
  length : R → ℕ
  /-- The two indices $(i_0, i_1)$, as a function of the coins. -/
  indices : (r : R) → Fin (length r) × Fin (length r)
  /-- The output bit, from the coins and the key. -/
  guess : (r : R) → K (length r) → Bool

/-- **Index-hiding experiment.** For key generation $\mathrm{Gen}_N(i)$ at one security parameter,
an index-hiding adversary $A$ and a bit $b$: draw coins $r$ of $A$, let $N = N(r)$ and
$(i_0, i_1) = (i_0(r), i_1(r))$, draw a key $k$ from $\mathrm{Gen}_N(i_b)$, where $i_b$ is $i_0$ for
$b = 0$ and $i_1$ for $b = 1$, and output the bit $b'(r, k)$ of $A$.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definition 2.1, p. 126 (its index-hiding game);
its Section 2 (p. 125) says that this definition follows that of Pavel Hubáček and Daniel Wichs,
ITCS (2015). -/
noncomputable def indexHidingExp {K : ℕ → Type*} {R : Type*} (gen : (N : ℕ) → Fin N → PMF (K N))
    (A : IndexHidingAdversary K R) (b : Bool) : PMF Bool :=
  A.coins.bind fun r =>
    (gen (A.length r) (bif b then (A.indices r).2 else (A.indices r).1)).map (A.guess r)

/-- **Index-hiding advantage.** The advantage of an index-hiding adversary $A$ against key
generation $\mathrm{Gen}$ is the absolute difference
$\lvert \Pr[A \text{ outputs } 1 \mid b = 0] - \Pr[A \text{ outputs } 1 \mid b = 1] \rvert$ between
the probabilities that, in the index-hiding experiment, $A$ outputs $1$ on a key generated at its
first index $i_0$ and on one generated at its second index $i_1$.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definition 2.1, p. 126 (its index-hiding
condition), in the distinguishing form; its Section 2 (p. 125) says that this definition follows
that of Pavel Hubáček and Daniel Wichs, ITCS (2015). -/
noncomputable def indexHidingAdvantage {K : ℕ → Type*} {R : Type*}
    (gen : (N : ℕ) → Fin N → PMF (K N)) (A : IndexHidingAdversary K R) : ℝ :=
  advantage (indexHidingExp gen A false) (indexHidingExp gen A true)

/-- **The guessing form of the index-hiding advantage.** For the experiment that draws a uniform bit
$b$, runs the index-hiding experiment with $b$ and outputs whether the adversary's bit $b'$ equals
$b$, the guessing advantage $\lvert \Pr[b' = b] - 1/2 \rvert$ is half the index-hiding advantage of
the adversary.

Source: derived here; the guessing form is that of Tatsuaki Okamoto, Krzysztof Pietrzak, Brent
Waters, Daniel Wichs, "New Realizations of Somewhere Statistically Binding Hashing and Positional
Accumulators", ASIACRYPT (2015), LNCS 9452, pp. 121–145, read in Springer's published version,
Definition 2.1, p. 126 (its index-hiding condition). -/
theorem guessAdvantage_bitGame_indexHidingExp {K : ℕ → Type*} {R : Type*}
    (gen : (N : ℕ) → Fin N → PMF (K N)) (A : IndexHidingAdversary K R) :
    guessAdvantage (bitGame (indexHidingExp gen A)) = indexHidingAdvantage gen A / 2 := by
  rw [guessAdvantage_bitGame, indexHidingAdvantage, advantage_comm]

/-- **Index hiding.** Key generation $\mathrm{Gen}_{n,N}(i)$ is index hiding for a class of
admissible adversary families, with coins in a nonempty set $R_n$ at each security parameter $n$,
when every admissible family $(A_n)_n$ whose input lengths satisfy $N(r) \le 2^n$ for every $n$ and
all coins $r$ of $A_n$ has negligible advantage: the index-hiding advantage of $A_n$ against key
generation at security parameter $n$ is bounded by a negligible function of $n$. At each security
parameter $n$ the adversary $A_n$ chooses, from its coins, an input length $N \le 2^n$ and two
indices $i_0, i_1$, gets a key generated at $i_0$ or at $i_1$, and its advantage is the absolute
difference between the probabilities that it outputs $1$ in the two cases. The source bounds instead
the guessing advantage $\lvert \Pr[b' = b] - 1/2 \rvert$ of the experiment with a uniform bit $b$,
which is half of it (proved above). The alphabet is fixed, so the adversary does not choose a block
length, as the source's attacker does. Computational indistinguishability is the case where the
admissible families are the efficient (probabilistic polynomial-time) ones; the library has no such
class, so the class is a parameter. As in the library's other asymptotic security notions, the coin
sets are nonempty, and the notion holds vacuously when no family is admissible.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definition 2.1, p. 126 (its index-hiding
condition); its Section 2 (p. 125) says that this definition follows that of Pavel Hubáček and
Daniel Wichs, ITCS (2015). -/
@[nolint unusedArguments]
def IndexHiding {K : ℕ → ℕ → Type*} (gen : (n N : ℕ) → Fin N → PMF (K n N)) (R : ℕ → Type*)
    [∀ n, Nonempty (R n)] (Admissible : ((n : ℕ) → IndexHidingAdversary (K n) (R n)) → Prop) :
    Prop :=
  AsymptoticallySecure (fun n A => indexHidingAdvantage (gen n) A)
    fun A => Admissible A ∧ ∀ n r, (A n).length r ≤ 2 ^ n

/-- **Index-hiding adversaries within the length bound exist.** For every family of key sets and
nonempty coin sets $R_n$ there is a family $(A_n)_n$ of index-hiding adversaries whose input lengths
satisfy $N(r) \le 2^n$ for every security parameter $n$ and all coins $r$: at each $n$, with a fixed
coin value, the adversary that chooses the input length $1$ and the indices $i_0 = i_1 = 0$ and
outputs $1$.

Source: derived here. -/
theorem exists_indexHidingAdversary_length_le {K : ℕ → ℕ → Type*} {R : ℕ → Type*}
    [∀ n, Nonempty (R n)] :
    ∃ A : (n : ℕ) → IndexHidingAdversary (K n) (R n), ∀ n r, (A n).length r ≤ 2 ^ n :=
  ⟨fun _ => ⟨PMF.pure (Classical.arbitrary _), fun _ => 1, fun _ => (0, 0), fun _ _ => true⟩,
    fun _ _ => Nat.one_le_two_pow⟩

/-! ### Somewhere statistical binding -/

/-- **Binding at a position.** The keyed hash with local openings of one key is binding at position
$i$ when no digest has two valid local openings at position $i$ to different values: for all digests
$c$, values $u, u'$ and openings $\pi, \pi'$, if the verifier accepts $u$ at position $i$ against
$c$ with $\pi$ and accepts $u'$ at position $i$ against $c$ with $\pi'$, then $u = u'$.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definition 2.2, p. 126 (the condition on one key
that no digest has valid openings at a given index to two different values); its Section 2 (p. 125)
says that this definition follows that of Pavel Hubáček and Daniel Wichs, ITCS (2015). -/
def BindingAt {N : ℕ} {Γ C P : Type*} (V : VectorCommitmentScheme N Γ C P) (i : Fin N) : Prop :=
  ∀ (c : C) (x x' : Γ) (π π' : P), V.verify i x c π = true → V.verify i x' c π' = true → x = x'

/-- **Binding at a position and the position-binding game.** The keyed hash with local openings of
one key is binding at position $i$ exactly when no output wins the library's position-binding game
against it at position $i$: there is no digest $c$ with two value–opening pairs $(u, \pi)$ and
$(u', \pi')$ that both verify at position $i$ against $c$ and have $u \ne u'$.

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

/-- **Binding of the digest.** If the keyed hash with local openings of one key has correct openings
(for every input $x$ and position $j$, the opening of $x$ at $j$ verifies $x_j$ at $j$ against the
digest of $x$) and is binding at position $i$, then two inputs with the same digest agree at
position $i$: $H(x) = H(x')$ implies $x_i = x'_i$.

Source: derived here; Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New
Realizations of Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT
(2015), LNCS 9452, pp. 121–145, read in Springer's published version, footnote 3 to Definition 2.2
(p. 126), note that binding with respect to openings implies the binding of the digest of their
Definition 2.1. -/
theorem BindingAt.eq_of_commit_eq {N : ℕ} {Γ C P : Type*} {V : VectorCommitmentScheme N Γ C P}
    {i : Fin N} (hb : BindingAt V i) (hc : V.Correct) {x x' : Fin N → Γ}
    (h : V.commit x = V.commit x') : x i = x' i :=
  hb (V.commit x) (x i) (x' i) (V.prove x i) (V.prove x' i) (hc x i) (by rw [h]; exact hc x' i)

/-- **Somewhere statistical binding.** Key generation gives, for a security parameter $n$, an input
length $N$ and a hidden index $i \in \{0, \dots, N - 1\}$, a distribution $\mathrm{Gen}_{n,N}(i)$ on
keys, and each key $k$ gives a keyed hash with local openings over the alphabet $\Gamma$: a digest
$H_k(x)$ of each input $x \in \Gamma^N$, an opening $\mathrm{Open}_k(x, j)$ of each position $j$,
and a verifier that accepts or rejects a value $u \in \Gamma$ at a position $j$ against a digest $c$
with an opening $\pi$. They are somewhere statistically binding when, for all input lengths
$N_n \le 2^n$ and indices $i_n \in \{0, \dots, N_n - 1\}$ chosen for each security parameter $n$,
the probability that a key drawn from $\mathrm{Gen}_{n,N_n}(i_n)$ is not binding at position $i_n$,
that is, that some digest has two valid local openings at position $i_n$ to different values, is
bounded by a negligible function of $n$. The probability of a set of keys is its outer measure under
the key distribution. Nothing is required at input lengths $N > 2^n$, as the source's input lengths
satisfy $L \le 2^\lambda$. The alphabet is fixed, while the source's block length $s$ is a
parameter. The source calls the case of probability $1$, where every key that key generation outputs
with positive probability is binding, perfectly binding.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definition 2.2, pp. 126–127 (its statistical
binding condition for openings, and perfect binding); its Section 2 (p. 125) says that this
definition follows that of Pavel Hubáček and Daniel Wichs, ITCS (2015). -/
def SomewhereStatisticallyBinding {Γ : Type*} {K C P : ℕ → ℕ → Type*}
    (gen : (n N : ℕ) → Fin N → PMF (K n N))
    (H : (n N : ℕ) → K n N → VectorCommitmentScheme N Γ (C n N) (P n N)) : Prop :=
  ∀ (N : ℕ → ℕ) (i : (n : ℕ) → Fin (N n)), (∀ n, N n ≤ 2 ^ n) → NegligibleAdv fun n =>
    ((gen n (N n) (i n)).toOuterMeasure {k | ¬ BindingAt (H n (N n) k) (i n)}).toReal

/-- **Perfect binding implies somewhere statistical binding.** If for every security parameter $n$,
input length $N \le 2^n$, index $i$ and key $k$ that $\mathrm{Gen}_{n,N}(i)$ outputs with positive
probability the keyed hash with local openings of $k$ is binding at position $i$, then key
generation and these hashes are somewhere statistically binding.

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

/-- **Somewhere statistical binding of the digest.** Key generation gives, for a security parameter
$n$, an input length $N$ and a hidden index $i \in \{0, \dots, N - 1\}$, a distribution
$\mathrm{Gen}_{n,N}(i)$ on keys, and each key $k$ gives a keyed hash without openings, a digest
$h_k(x)$ of each input $x \in \Gamma^N$. They bind the digest statistically when, for all input
lengths $N_n \le 2^n$ and indices $i_n \in \{0, \dots, N_n - 1\}$ chosen for each security parameter
$n$, the probability that a key $k$ drawn from $\mathrm{Gen}_{n,N_n}(i_n)$ admits two inputs $x, x'$
with $h_k(x) = h_k(x')$ and $x_{i_n} \ne x'_{i_n}$ is bounded by a negligible function of $n$. The
probability of a set of keys is its outer measure under the key distribution. Nothing is required at
input lengths $N > 2^n$, as the source's input lengths satisfy $L \le 2^\lambda$. The alphabet is
fixed, while the source's block length $s$ is a parameter.

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definition 2.1, p. 126 (its statistical binding
condition for digests); its Section 2 (p. 125) says that this definition follows that of Pavel
Hubáček and Daniel Wichs, ITCS (2015). -/
def SomewhereStatisticallyBindingDigest {Γ : Type*} {K C : ℕ → ℕ → Type*}
    (gen : (n N : ℕ) → Fin N → PMF (K n N)) (h : (n N : ℕ) → K n N → (Fin N → Γ) → C n N) :
    Prop :=
  ∀ (N : ℕ → ℕ) (i : (n : ℕ) → Fin (N n)), (∀ n, N n ≤ 2 ^ n) → NegligibleAdv fun n =>
    ((gen n (N n) (i n)).toOuterMeasure
      {k | ∃ x x' : Fin (N n) → Γ, h n (N n) k x = h n (N n) k x' ∧ x (i n) ≠ x' (i n)}).toReal

/-- **Binding with respect to openings binds the digest.** If key generation and the keyed hashes
with local openings of its keys have correct openings and are somewhere statistically binding, then
key generation and the digest maps $x \mapsto H_k(x)$ of these hashes bind the digest statistically.

Source: derived here; Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New
Realizations of Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT
(2015), LNCS 9452, pp. 121–145, read in Springer's published version, footnote 3 to Definition 2.2
(p. 126), note that binding with respect to openings implies the binding of the digest of their
Definition 2.1. -/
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

/-- **Somewhere statistically binding (SSB) hash with local openings.** Key generation gives, for a
security parameter $n$, an input length $N$ and a hidden index $i \in \{0, \dots, N - 1\}$, a
distribution $\mathrm{Gen}_{n,N}(i)$ on keys, and each key $k$ gives a keyed hash with local
openings over the alphabet $\Gamma$ whose digests are bit strings of length $\ell(n, N)$ and whose
local openings are bit strings of length $p(n, N)$. They form an SSB hash for a class of admissible
adversary families, with coins in nonempty sets $R_n$, when
* the digest length $\ell$ and the opening length $p$ are $\mathrm{poly}(n, \log N)$, at every input
  length $N$;
* honest local openings verify for every key that key generation outputs, at input lengths
  $N \le 2^n$;
* keys generated at two indices that an admissible family chooses from its coins, together with an
  input length $N \le 2^n$, are indistinguishable (index hiding);
* for input lengths $N \le 2^n$ and indices chosen arbitrarily at each security parameter, the
  probability that a key generated at an index $i$ admits a digest with two valid local openings at
  position $i$ to different values is negligible (somewhere statistical binding).

The alphabet is fixed, while the source's block length $s$ is a parameter; local openings are
computed deterministically; and efficiency is not modelled. The source's lengths $\ell(\lambda, s)$
and $p(\lambda, s)$ do not depend on the input length $L \le 2^\lambda$, while here they may depend
on $N$ and are bounded by $\mathrm{poly}(n, \log N)$ at every input length. The other requirements
concern the input lengths $N \le 2^n$, as in the source. The source's binding of the digest itself
(its Definition 2.1) is not a separate requirement: it follows from correct openings and binding
with respect to openings (proved above). Since verification is an arbitrary function, the bound on
the opening length does not make openings local in the source's sense: a verifier that searches all
inputs for one with the given digest needs no openings, so a key generation admits an SSB hash with
local openings exactly when it is index hiding and admits a keyed hash without openings, with
digests of length $\mathrm{poly}(n, \log N)$, that binds its digest statistically, the source's
Definition 2.1 with these conventions (proved below).

Source: Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel Wichs, "New Realizations of
Somewhere Statistically Binding Hashing and Positional Accumulators", ASIACRYPT (2015), LNCS 9452,
pp. 121–145, read in Springer's published version, Definitions 2.1 and 2.2 (pp. 125–127); its
Section 2 (p. 125) says that this definition follows that of Pavel Hubáček and Daniel Wichs, ITCS
(2015). -/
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
/-- **Brute-force verification.** For a keyed hash without openings, a digest
$h_k(x) \in \{0,1\}^{\ell(n,N)}$ of each input $x \in \Gamma^N$ for each key $k$, the brute-force
hash of $h$ is, for each key $k$, the keyed hash with local openings whose digest of $x$ is
$h_k(x)$, whose openings are the empty bit string, and whose verifier accepts the value $u$ at
position $j$ against the digest $c$ exactly when some input $x$ with $h_k(x) = c$ has $x_j = u$.

Source: derived here. -/
noncomputable def bruteForceHash {Γ : Type*} {K : ℕ → ℕ → Type*} {ℓ : ℕ → ℕ → ℕ}
    (h : (n N : ℕ) → K n N → (Fin N → Γ) → (Fin (ℓ n N) → Bool)) (n N : ℕ) (k : K n N) :
    VectorCommitmentScheme N Γ (Fin (ℓ n N) → Bool) (Fin 0 → Bool) where
  commit := h n N k
  prove _ _ := Fin.elim0
  verify j u c _ := decide (∃ x : Fin N → Γ, h n N k x = c ∧ x j = u)

/-- **The brute-force verifier.** The verifier of the brute-force hash of $h$ for a key $k$ accepts
the value $u$ at position $j$ against the digest $c$, with the empty opening, exactly when some
input $x$ with $h_k(x) = c$ has $x_j = u$.

Source: derived here. -/
@[simp]
theorem bruteForceHash_verify_eq_true_iff {Γ : Type*} {K : ℕ → ℕ → Type*} {ℓ : ℕ → ℕ → ℕ}
    (h : (n N : ℕ) → K n N → (Fin N → Γ) → (Fin (ℓ n N) → Bool)) (n N : ℕ) (k : K n N)
    (j : Fin N) (u : Γ) (c : Fin (ℓ n N) → Bool) (π : Fin 0 → Bool) :
    (bruteForceHash h n N k).verify j u c π = true ↔ ∃ x : Fin N → Γ, h n N k x = c ∧ x j = u := by
  simp [bruteForceHash]

/-- **Local openings add nothing when verification is unrestricted.** Let key generation
$\mathrm{Gen}_{n,N}(i)$ be index hiding for a class of admissible adversary families with coins in
nonempty sets $R_n$, and let a keyed hash without openings, a digest
$h_k(x) \in \{0,1\}^{\ell(n,N)}$ of each input $x \in \Gamma^N$ for each key $k$, have a digest
length $\ell$ that is $\mathrm{poly}(n, \log N)$ and bind its digest statistically. Then key
generation and the brute-force hash of $h$, whose openings are empty and whose verifier searches all
inputs for one with the given digest, form an SSB hash with local openings for the same class, with
opening length $0$.

Source: derived here, for the notions of Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel
Wichs, "New Realizations of Somewhere Statistically Binding Hashing and Positional Accumulators",
ASIACRYPT (2015), LNCS 9452, pp. 121–145, read in Springer's published version, Definitions 2.1 and
2.2 (pp. 125–127). -/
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

/-- **SSB hashes with and without local openings.** Key generation $\mathrm{Gen}_{n,N}(i)$ forms an
SSB hash with local openings for a class of admissible adversary families with coins in nonempty
sets $R_n$, with some digest and opening lengths $\ell$ and $p$ and some keyed hash with local
openings, exactly when it is index hiding for that class and some keyed hash without openings, a
digest $h_k(x) \in \{0,1\}^{\ell(n,N)}$ of each input $x \in \Gamma^N$ for each key $k$, has a
digest length $\ell$ that is $\mathrm{poly}(n, \log N)$ and binds its digest statistically.
Verification is an arbitrary function, as in brute-force verification.

Source: derived here, for the notions of Tatsuaki Okamoto, Krzysztof Pietrzak, Brent Waters, Daniel
Wichs, "New Realizations of Somewhere Statistically Binding Hashing and Positional Accumulators",
ASIACRYPT (2015), LNCS 9452, pp. 121–145, read in Springer's published version, Definitions 2.1 and
2.2 (pp. 125–127). -/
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
