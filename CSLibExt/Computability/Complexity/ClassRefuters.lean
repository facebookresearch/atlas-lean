/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Computability.Partrec
public import CSLibExt.Computability.Complexity.ConstructiveSeparation
public import MathlibExt.Probability.Streaming.Algorithm

/-!
# Refuters for a function against a class of probabilistic algorithms

A probabilistic algorithm `C` on `n`-bit inputs (`ProbAlgorithm n`) has a description `⟨C⟩`, a
number `m` of fair coins and an output `C(x; r)` for every input `x ∈ {0,1}ⁿ` and coin string
`r ∈ {0,1}ᵐ`. A class `𝒞 = ⋃ₙ 𝒞ₙ` of probabilistic algorithms is a family of sets `𝒞 n`. A
refuter for `f : {0,1}* → {0,1}*` against `𝒞` maps `(1ⁿ, ⟨C⟩)`, for every `n` and every
`C ∈ 𝒞ₙ`, to an `x ∈ {0,1}ⁿ` with `Pr[C(x) = f(x)] < 2/3` (`ProbAlgorithm.FailsAt`).

Probabilities over coin strings are counted with `Set.ncard`, as in
`Cslib.Complexity.Classes.BPP`. A refuter is an algorithm, a partial recursive function
(Mathlib's `Partrec`) that halts with such an output on these inputs. An FP-refuter is a
polynomial-time computable function (`IsPolyTime`, the predicate defining
`MetaMathlibExt.ComplexityTheory.P`), and a BPP-refuter is a polynomial-time computable function
that also reads a uniformly random coin string of polynomial length, as the refuters of
`Cslib.Complexity.Refuters.IsBPPRefuter` do.

The class `str-TISP[t(n), s(n)]` (`strTISP`) consists of the probabilistic one-pass streaming
algorithms with description length `n` that on `n`-bit inputs run in time `t(n)` and space
`s(n)`. Its streaming algorithms are the randomized streaming algorithms over `{0,1}` of
`MathlibExt.Probability.Streaming.StreamingAlgorithm`, with seeds uniform in `{0,1}ᵐ`. Such an
algorithm has neither a description nor a running time: both come from a machine model, which is
a parameter of `strTISP`, a relation `Runs`, as the security of `Cslib.Crypto.PRG.PRGSecure` is
relative to a parameter `Admissible`. The parameter cannot be replaced by descriptions and running
times that range freely: the class would then contain, for every description `d` of length `n`,
an algorithm that ignores its input and outputs `f(A(1ⁿ, d))`, so no refuter `A` would exist, for
any `f` (the tests check this). A streaming algorithm outputs a real number; it outputs the
bitstring `y` when that number is `Encodable.encode y`, Mathlib's natural-number code of `y`.

## Main definitions

- `ProbAlgorithm`: probabilistic algorithms on `n`-bit inputs, with a description.
- `ProbAlgorithm.FailsAt`: `C` fails to compute `f` on `x`, that is, `Pr[C(x) = f(x)] < 2/3`.
- `IsRefuter`, `IsFPRefuter`, `IsBPPRefuter`: refuters, FP-refuters and BPP-refuters for `f`
  against a class.
- `strTISP`: the class `str-TISP[t(n), s(n)]`, relative to a machine model.

## References

- Lijie Chen, Roei Tell and Ryan Williams, "Derandomization vs Refutation: A Unified Framework
  for Characterizing Derandomization", FOCS (2023), ECCC TR23-105.
-/

@[expose] public section

namespace Cslib.Complexity.ClassRefuters

open MetaMathlibExt.ComplexityTheory (IsPolyTime)
open Cslib.Complexity.Refuters (unary)
open MathlibExt.Probability.Streaming (StreamingAlgorithm)

/-- **Probabilistic algorithm on $n$-bit inputs.** A probabilistic algorithm $C$ on $n$-bit
inputs consists of a description $\langle C \rangle \in \{0,1\}^*$, a number $m$ of fair coins,
and an output $C(x; r) \in \{0,1\}^*$ for every input $x \in \{0,1\}^n$ and every coin string
$r \in \{0,1\}^m$. On the input $x$ it outputs $C(x; r)$ for $r$ uniform in $\{0,1\}^m$. Nothing
here relates the description to the outputs.

Source: Lijie Chen, Roei Tell and Ryan Williams, "Derandomization vs Refutation: A Unified
Framework for Characterizing Derandomization", FOCS (2023), ECCC TR23-105. -/
structure ProbAlgorithm (n : ℕ) where
  /-- The description $\langle C \rangle$. -/
  desc : List Bool
  /-- The number $m$ of coins. -/
  coins : ℕ
  /-- The output $C(x; r)$ on the input $x$ with the coin string $r$. -/
  run : (Fin n → Bool) → (Fin coins → Bool) → List Bool

/-- **Inputs on which a probabilistic algorithm fails to compute $f$.** Let $C$ be a
probabilistic algorithm on $n$-bit inputs with $m$ coins, let $f : \{0,1\}^* \to \{0,1\}^*$ and
let $x \in \{0,1\}^n$. Then $C$ fails to compute $f$ on $x$ when $\Pr_r[C(x; r) = f(x)] < 2/3$
for $r$ uniform in $\{0,1\}^m$, that is, when $3N < 2 \cdot 2^m$, where $N$ is the number of
coin strings $r \in \{0,1\}^m$ with $C(x; r) = f(x)$.

Source: Lijie Chen, Roei Tell and Ryan Williams, "Derandomization vs Refutation: A Unified
Framework for Characterizing Derandomization", FOCS (2023), ECCC TR23-105. -/
def ProbAlgorithm.FailsAt {n : ℕ} (C : ProbAlgorithm n) (f : List Bool → List Bool)
    (x : Fin n → Bool) : Prop :=
  3 * Set.ncard {r : Fin C.coins → Bool | C.run x r = f (List.ofFn x)} < 2 * 2 ^ C.coins

/-- **Refuter for $f$ against $\mathcal{C}$.** Let $\mathcal{C} = \bigcup_n \mathcal{C}_n$, where
$\mathcal{C}_n$ is a set of probabilistic algorithms on $n$-bit inputs, and let
$f : \{0,1\}^* \to \{0,1\}^*$. An algorithm $A$ on pairs of bitstrings, that is, a partial
recursive function from pairs of bitstrings to bitstrings (Mathlib's `Partrec`), is a refuter for
$f$ against $\mathcal{C}$ when for every $n$ and every $C \in \mathcal{C}_n$, $A$ halts on
$(1^n, \langle C \rangle)$ and outputs some $x \in \{0,1\}^n$ with $\Pr_r[C(x; r) = f(x)] < 2/3$,
the probability being over the coins $r$ of $C$. Here $1^n$ is the string of $n$ ones.

Source: Lijie Chen, Roei Tell and Ryan Williams, "Derandomization vs Refutation: A Unified
Framework for Characterizing Derandomization", FOCS (2023), ECCC TR23-105. -/
def IsRefuter (𝒞 : (n : ℕ) → Set (ProbAlgorithm n)) (f : List Bool → List Bool)
    (A : List Bool × List Bool →. List Bool) : Prop :=
  Partrec A ∧ ∀ n, ∀ C ∈ 𝒞 n, ∃ x : Fin n → Bool,
    List.ofFn x ∈ A (unary n, C.desc) ∧ C.FailsAt f x

/-- **FP-refuter for $f$ against $\mathcal{C}$.** Let $\mathcal{C} = \bigcup_n \mathcal{C}_n$,
where $\mathcal{C}_n$ is a set of probabilistic algorithms on $n$-bit inputs, and let
$f : \{0,1\}^* \to \{0,1\}^*$. A function $A$ from pairs of bitstrings to bitstrings is an
FP-refuter for $f$ against $\mathcal{C}$ when it runs in deterministic polynomial time, that is,
it is polynomial-time computable with respect to the canonical bitstring encodings
(`MetaMathlibExt.ComplexityTheory.IsPolyTime`), and for every $n$ and every
$C \in \mathcal{C}_n$, $A(1^n, \langle C \rangle)$ is some $x \in \{0,1\}^n$ with
$\Pr_r[C(x; r) = f(x)] < 2/3$, the probability being over the coins $r$ of $C$. Here $1^n$ is the
string of $n$ ones.

Source: Lijie Chen, Roei Tell and Ryan Williams, "Derandomization vs Refutation: A Unified
Framework for Characterizing Derandomization", FOCS (2023), ECCC TR23-105. -/
def IsFPRefuter (𝒞 : (n : ℕ) → Set (ProbAlgorithm n)) (f : List Bool → List Bool)
    (A : List Bool × List Bool → List Bool) : Prop :=
  IsPolyTime A ∧ ∀ n, ∀ C ∈ 𝒞 n, ∃ x : Fin n → Bool,
    A (unary n, C.desc) = List.ofFn x ∧ C.FailsAt f x

/-- **BPP-refuter for $f$ against $\mathcal{C}$.** Let $\mathcal{C} = \bigcup_n \mathcal{C}_n$,
where $\mathcal{C}_n$ is a set of probabilistic algorithms on $n$-bit inputs, and let
$f : \{0,1\}^* \to \{0,1\}^*$. A randomized algorithm given by a polynomial $q$ with
natural-number coefficients and a function $A$ from triples of bitstrings to bitstrings, run on
the input $(1^n, \langle C \rangle)$ with a uniformly random coin string
$r \in \{0,1\}^{q(n + |\langle C \rangle|)}$ and outputting $A(1^n, \langle C \rangle, r)$, is a
BPP-refuter for $f$ against $\mathcal{C}$ when it runs in probabilistic polynomial time, that is,
$A$ is polynomial-time computable with respect to the canonical bitstring encodings
(`MetaMathlibExt.ComplexityTheory.IsPolyTime`), and for every $n$ and every
$C \in \mathcal{C}_n$ it outputs, with probability at least $2/3$ over $r$, some
$x \in \{0,1\}^n$ with $\Pr_{r'}[C(x; r') = f(x)] < 2/3$, the probability being over the coins
$r'$ of $C$: at least $\frac{2}{3} \cdot 2^{q(n + |\langle C \rangle|)}$ coin strings $r$ give
such an output. Here $1^n$ is the string of $n$ ones.

Source: Lijie Chen, Roei Tell and Ryan Williams, "Derandomization vs Refutation: A Unified
Framework for Characterizing Derandomization", FOCS (2023), ECCC TR23-105. -/
def IsBPPRefuter (𝒞 : (n : ℕ) → Set (ProbAlgorithm n)) (f : List Bool → List Bool)
    (q : Polynomial ℕ) (A : List Bool × List Bool × List Bool → List Bool) : Prop :=
  IsPolyTime A ∧ ∀ n, ∀ C ∈ 𝒞 n,
    2 * 2 ^ q.eval (n + C.desc.length) ≤
      3 * Set.ncard {r : Fin (q.eval (n + C.desc.length)) → Bool | ∃ x : Fin n → Bool,
        A (unary n, C.desc, List.ofFn r) = List.ofFn x ∧ C.FailsAt f x}

/-- **The class $\mathrm{str}\text{-}\mathrm{TISP}$, relative to a machine model.** Let
$t, s : \mathbb{N} \to \mathbb{N}$, and let a machine model be given as a relation
$\mathrm{Runs}(d, n, m, s', S, T)$ between a description $d \in \{0,1\}^*$, natural numbers
$n$, $m$, $s'$ and $T$, and a randomized one-pass streaming algorithm $S$ over $\{0,1\}$ with
$s'$ bits of memory and seeds in $\{0,1\}^m$ (`StreamingAlgorithm Bool (Fin m → Bool) s'`), read
as: the program with description $d$, run on $n$-bit inputs with $m$ coins, is $S$ and halts
within $T$ steps on every input and every seed. Nothing is assumed of the relation. On $n$-bit
inputs, the class $\mathrm{str}\text{-}\mathrm{TISP}[t(n), s(n)]$ of the probabilistic one-pass
streaming algorithms with description length $n$ that run in time $t(n)$ and space $s(n)$
consists of the probabilistic algorithms $C$, with $m$ coins, such that
$|\langle C \rangle| = n$ and there are $s' \le s(n)$ and such an $S$ with
$\mathrm{Runs}(\langle C \rangle, n, m, s', S, t(n))$ and, for every $x \in \{0,1\}^n$ and every
$r \in \{0,1\}^m$, the real output of $S$ on the stream $x$ with seed $r$ is
$\mathrm{encode}(C(x; r))$, Mathlib's natural-number code of the bitstring $C(x; r)$
(`Encodable.encode`). As for `StreamingAlgorithm`, the seed is not counted in the memory.

Source: Lijie Chen, Roei Tell and Ryan Williams, "Derandomization vs Refutation: A Unified
Framework for Characterizing Derandomization", FOCS (2023), ECCC TR23-105. -/
def strTISP
    (Runs : List Bool → (n m s' : ℕ) → StreamingAlgorithm Bool (Fin m → Bool) s' → ℕ → Prop)
    (t s : ℕ → ℕ) (n : ℕ) : Set (ProbAlgorithm n) :=
  {C | C.desc.length = n ∧ ∃ s' ≤ s n, ∃ S : StreamingAlgorithm Bool (Fin C.coins → Bool) s',
    Runs C.desc n C.coins s' S (t n) ∧
      ∀ x r, S.output r (List.ofFn x) = (Encodable.encode (C.run x r) : ℝ)}

end Cslib.Complexity.ClassRefuters
