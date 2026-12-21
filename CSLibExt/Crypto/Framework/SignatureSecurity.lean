/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Asymptotic

/-!
# Signature schemes of polynomial-time algorithms and polynomial-time forgers

The signature schemes and forgers of `CSLibExt.Crypto.Framework.Games` are concrete, and the
admissible class `PolyQueryBounded` of `CSLibExt.Crypto.Framework.Asymptotic` bounds only the
number of queries. This file gives the polynomial-time model for schemes on bitstrings.

* `bitSigScheme ℓ qG qS G S V n`: the signature scheme, at security parameter `n`, of bitstring
  algorithms `G`, `S` and `V` for `ℓ(n)`-bit messages, with `qG(n)` uniform key-generation coins
  and `qS(n)` uniform signing coins. Efficiency is `IsPolyTime` of `G`, `S` and `V`, and
  correctness is `SigScheme.Correct`; both are separate hypotheses.
* `SigInput`, `sigRounds`, `bitSigForger`: forgers in the transcript model of a polynomial-time
  oracle algorithm, as `cca1Rounds` and `cca1Adversary` for chosen-ciphertext attacks. A
  transcript function reads the unary security parameter, the public key, the random tape and
  the signing queries so far with their answers, and either asks a query or stops.
* `IsPolyTimeSigForger ℓ q`: the forger families of polynomial-time transcript functions with
  polynomially many coins and at most `q(n)` signing queries (`bitSigForger_queryBounded`), an
  admissible class for `AsymptoticallySecure`; it is contained in `PolyQueryBounded`
  (`IsPolyTimeSigForger.polyQueryBounded`).
* `PolyTimeSigSecure ℓ Sch q`: existential unforgeability under chosen-message attacks with at
  most `q(n)` queries, against that class; `polyTimeSigSecure_iff` unfolds it, and
  `PolyQuerySigSecure.polyTimeSigSecure` derives it from security against polynomial-query
  forgers.

A transcript function runs in time polynomial in the length of its input, which contains the
public key and the signatures received. For schemes whose keys and signatures have polynomially
bounded length, such as schemes of polynomial-time algorithms, this is polynomial in `n`.

## References

* O. Goldreich, *Foundations of Cryptography, Volume 2: Basic Applications*, Cambridge University
  Press, 2004.
-/

@[expose] public section

namespace Cslib.Crypto.Framework

open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Probability.PMF (uniformOfFintype)

local notation "Bits" => List Bool

/-- **Signature scheme of bitstring algorithms.** Let $\ell$, $q_G$ and $q_S$ be polynomials with
natural-number coefficients, let $G$ send pairs of bitstrings to pairs of bitstrings, $S$
quadruples of bitstrings to bitstrings and $V$ quadruples of bitstrings to booleans, and write
$1^n$ for the string of $n$ true bits. At security parameter $n$, the scheme for $\ell(n)$-bit
messages, with bitstring keys and signatures, is as follows. Key generation outputs the pair
$(pk, sk) = G(1^n, r)$ of a public and a secret key for a uniformly random $q_G(n)$-bit string
$r$; signing a message $m$ with $sk$ outputs $S(1^n, sk, m, r)$ for a uniformly random
$q_S(n)$-bit string $r$; and a signature $\sigma$ on $m$ is valid for $pk$ when
$V(1^n, pk, m, \sigma)$ is true. Messages and coin strings are passed as the lists of their bits.
Neither efficiency nor correctness is part of the definition.

Source: O. Goldreich, "Foundations of Cryptography, Volume 2: Basic Applications", Cambridge
University Press, 2004. -/
noncomputable def bitSigScheme (ℓ qG qS : Polynomial ℕ) (G : Bits × Bits → Bits × Bits)
    (S : Bits × Bits × Bits × Bits → Bits) (V : Bits × Bits × Bits × Bits → Bool) (n : ℕ) :
    SigScheme (Fin (ℓ.eval n) → Bool) Bits Bits Bits where
  gen := (uniformOfFintype (Fin (qG.eval n) → Bool)).map fun r =>
    G (List.replicate n true, List.ofFn r)
  sign sk m := (uniformOfFintype (Fin (qS.eval n) → Bool)).map fun r =>
    S (List.replicate n true, sk, List.ofFn m, List.ofFn r)
  verify pk m σ := V (List.replicate n true, pk, List.ofFn m, σ)

/-- **Input of a forger's transcript function.** The type of quadruples of three bitstrings and a
list of pairs of bitstrings, read as the security parameter $n$ in unary, the public key, the
random tape, and the transcript: the signing queries asked so far, in order, each as the pair of
the list of bits of the queried message and the signature received. -/
abbrev SigInput := Bits × Bits × Bits × List (Bits × Bits)

/-- **Signing rounds of a transcript function.** Let $\ell$ be a message length and let `next`
send each input (`SigInput`) to a pair $(b, w)$ of a boolean and a bitstring. With $k$ queries
left, the rounds on an input $x$ stop and return $x$ if $k = 0$ or if $b$ is false for
$(b, w) = \mathrm{next}(x)$. Otherwise they ask the signing oracle for the $\ell$-bit message $m$
formed by the first $\ell$ bits of $w$, missing bits false, and on the answer $\sigma$ continue
with $k - 1$ queries left from $x$ with the pair of the list of bits of $m$ and $\sigma$ appended
to its transcript. -/
def sigRounds (ℓ : ℕ) (next : SigInput → Bool × Bits) (input : SigInput) :
    ℕ → OracleComp (Fin ℓ → Bool) Bits SigInput
  | 0 => .pure input
  | k + 1 =>
      let request := next input
      if request.1 then
        let m : Fin ℓ → Bool := fun i => request.2.getD i.val false
        .liftBind m fun σ =>
          sigRounds ℓ next (input.1, input.2.1, input.2.2.1, input.2.2.2 ++ [(List.ofFn m, σ)]) k
      else .pure input

/-- **Forger of transcript functions.** Let $\ell$, $c$ and $q$ be polynomials with
natural-number coefficients, let `next` send inputs (`SigInput`) to pairs of a boolean and a
bitstring, and let `output` send inputs to pairs of bitstrings. At security parameter $n$ the
forger draws a uniformly random $c(n)$-bit string $r$, passed as the list of its bits, as its
coins. On a public key $pk$, it runs the signing rounds of `next` (`sigRounds`) for
$\ell(n)$-bit messages with $q(n)$ queries left from the input $(1^n, pk, r, [\,])$, where $1^n$
is the string of $n$ true bits. On the input $x$ the rounds return, with
$(w, \sigma) = \mathrm{output}(x)$, it outputs the $\ell(n)$-bit message formed by the first
$\ell(n)$ bits of $w$, missing bits false, and the signature $\sigma$.

Source: O. Goldreich, "Foundations of Cryptography, Volume 2: Basic Applications", Cambridge
University Press, 2004. -/
noncomputable def bitSigForger (ℓ c q : Polynomial ℕ) (next : SigInput → Bool × Bits)
    (output : SigInput → Bits × Bits) (n : ℕ) :
    SigForger (Fin (ℓ.eval n) → Bool) Bits Bits Bits where
  coins := (uniformOfFintype (Fin (c.eval n) → Bool)).map List.ofFn
  forge pk r :=
    PFunctor.FreeM.bind
      (sigRounds (ℓ.eval n) next (List.replicate n true, pk, r, []) (q.eval n)) fun x =>
        .pure (fun i => (output x).1.getD i.val false, (output x).2)

/-- With `k` queries left, the rounds make at most `k` queries. -/
private theorem isQueryBoundedWith_sigRounds (ℓ : ℕ) (next : SigInput → Bool × Bits)
    {cont : SigInput → ℕ → Prop} (hcont : ∀ x j, cont x j) :
    ∀ (k : ℕ) (x : SigInput), FreeM.IsQueryBoundedWith cont k (sigRounds ℓ next x k)
  | 0, x => hcont x 0
  | k + 1, x => by
    rw [sigRounds]
    split
    · exact fun _ => isQueryBoundedWith_sigRounds ℓ next hcont k _
    · exact hcont x (k + 1)

/-- **A forger of transcript functions makes at most `q(n)` queries.** For all polynomials `ℓ`,
`c` and `q` with natural-number coefficients, transcript functions `next` and `output`, and every
security parameter `n`, the forger `bitSigForger ℓ c q next output n` makes at most `q(n)`
signing queries (`SigForger.QueryBounded`). -/
theorem bitSigForger_queryBounded (ℓ c q : Polynomial ℕ) (next : SigInput → Bool × Bits)
    (output : SigInput → Bits × Bits) (n : ℕ) :
    (bitSigForger ℓ c q next output n).QueryBounded (q.eval n) := fun _ _ =>
  FreeM.isQueryBounded_bind
    (isQueryBoundedWith_sigRounds _ next (fun _ _ => FreeM.isQueryBounded_pure _ _) _ _)

/-- **Polynomial-time forger families.** Let $\ell$ and $q$ be polynomials with natural-number
coefficients. A family $A$ of forgers, $A_n$ for $\ell(n)$-bit messages with bitstring public
keys, signatures and coins, is a polynomial-time forger family with at most $q(n)$ signing
queries when $A_n$ is the forger of transcript functions `bitSigForger ℓ c q next output n` for
every $n$, for some polynomial $c$ with natural-number coefficients and some polynomial-time
computable functions `next` and `output` on the inputs `SigInput`.

Source: O. Goldreich, "Foundations of Cryptography, Volume 2: Basic Applications", Cambridge
University Press, 2004. -/
def IsPolyTimeSigForger (ℓ q : Polynomial ℕ)
    (A : (n : ℕ) → SigForger (Fin (ℓ.eval n) → Bool) Bits Bits Bits) : Prop :=
  ∃ (c : Polynomial ℕ) (next : SigInput → Bool × Bits) (output : SigInput → Bits × Bits),
    IsPolyTime next ∧ IsPolyTime output ∧ A = bitSigForger ℓ c q next output

/-- **Polynomial-time forger families make polynomially many queries.** A polynomial-time forger
family with at most `q(n)` signing queries (`IsPolyTimeSigForger`) is in the admissible class
`PolyQueryBounded` of forger families whose number of signing queries is bounded by a
polynomial. -/
theorem IsPolyTimeSigForger.polyQueryBounded {ℓ q : Polynomial ℕ}
    {A : (n : ℕ) → SigForger (Fin (ℓ.eval n) → Bool) Bits Bits Bits}
    (hA : IsPolyTimeSigForger ℓ q A) : PolyQueryBounded (fun _ k F => F.QueryBounded k) A := by
  obtain ⟨c, next, output, -, -, rfl⟩ := hA
  exact ⟨q, bitSigForger_queryBounded ℓ c q next output⟩

/-- **Existential unforgeability against polynomial-time forgers.** Let $\ell$ and $q$ be
polynomials with natural-number coefficients and let $\Sigma$ be a family of signature schemes,
$\Sigma_n$ for $\ell(n)$-bit messages with bitstring keys and signatures. The family $\Sigma$ is
existentially unforgeable against polynomial-time forgers with at most $q(n)$ signing queries
when, for every polynomial-time forger family $A$ with at most $q(n)$ signing queries
(`IsPolyTimeSigForger`), the probability that $A_n$ wins the forgery experiment `sigGame`
against $\Sigma_n$, that is, outputs a message it never queried with a signature valid for the
public key, is negligible in $n$: there is $e : \mathbb{N} \to \mathbb{Q}$ such that the
probability is at most $e(n)$ for every $n$ and, for every $d \in \mathbb{N}$, $e(n) \le 1/n^d$
for all large enough $n$. With $q = 1$ the forgers make at most one signing query.

Source: O. Goldreich, "Foundations of Cryptography, Volume 2: Basic Applications", Cambridge
University Press, 2004. -/
def PolyTimeSigSecure (ℓ : Polynomial ℕ)
    (Sch : (n : ℕ) → SigScheme (Fin (ℓ.eval n) → Bool) Bits Bits Bits) (q : Polynomial ℕ) :
    Prop :=
  AsymptoticallySecure (fun n A => sigAdvantage (Sch n) A) (IsPolyTimeSigForger ℓ q)

/-- **Unforgeability against polynomial-time forgers, unfolded.** For polynomials `ℓ` and `q`
with natural-number coefficients and a family `Sch` of signature schemes for `ℓ(n)`-bit messages
with bitstring keys and signatures, `PolyTimeSigSecure ℓ Sch q` holds if and only if, for every
polynomial `c` with natural-number coefficients and all polynomial-time computable transcript
functions `next` and `output`, the forgery advantage of `bitSigForger ℓ c q next output n`
against `Sch n` is negligible in `n` (`NegligibleAdv`). -/
theorem polyTimeSigSecure_iff (ℓ : Polynomial ℕ)
    (Sch : (n : ℕ) → SigScheme (Fin (ℓ.eval n) → Bool) Bits Bits Bits) (q : Polynomial ℕ) :
    PolyTimeSigSecure ℓ Sch q ↔
      ∀ (c : Polynomial ℕ) (next : SigInput → Bool × Bits) (output : SigInput → Bits × Bits),
        IsPolyTime next → IsPolyTime output →
          NegligibleAdv fun n => sigAdvantage (Sch n) (bitSigForger ℓ c q next output n) := by
  constructor
  · exact fun h c next output hnext houtput => h _ ⟨c, next, output, hnext, houtput, rfl⟩
  · rintro h _ ⟨c, next, output, hnext, houtput, rfl⟩
    exact h c next output hnext houtput

/-- **Polynomial-query security implies polynomial-time security.** If a family of signature
schemes for `ℓ(n)`-bit messages with bitstring keys and signatures is secure against every forger
family with bitstring coins whose number of signing queries is bounded by a polynomial
(`PolyQuerySigSecure`), then it is existentially unforgeable against polynomial-time forgers with
at most `q(n)` signing queries (`PolyTimeSigSecure`) for every polynomial `q` with
natural-number coefficients. -/
theorem PolyQuerySigSecure.polyTimeSigSecure {ℓ : Polynomial ℕ}
    {Sch : (n : ℕ) → SigScheme (Fin (ℓ.eval n) → Bool) Bits Bits Bits}
    (h : PolyQuerySigSecure Sch fun _ => Bits) (q : Polynomial ℕ) : PolyTimeSigSecure ℓ Sch q :=
  fun A hA => h A hA.polyQueryBounded

end Cslib.Crypto.Framework
