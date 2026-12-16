/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Logics.Propositional.CookReckhowProperties

/-!
# Relativized complexity classes

The classes $\mathsf{PSPACE}^O$, $\mathsf{IP}^O$, $\mathsf{MIP}^O$, $\mathsf{PP}^O$,
$\mathsf{P}^O/\mathrm{poly}$, promise-$\mathsf{MA}^O$, $\mathsf{MA}\text{-}\mathsf{EXP}^O$,
$\mathsf{NEXP}^O[\mathrm{poly}]$ and $\mathrm{SIZE}^O(s)$ relative to an oracle $O$, and
polynomial-time functions relative to an oracle (`IsPolyTimeWithOracle`), next to `PWithOracle`
and `NPWithOracle` of `CSLibExt.Computability.Complexity.Classes`.

Modeling choices:

* An oracle machine is modeled as `evalOracle` models it: polynomial-time functions choose
  each query and the output from the input and the history of queries and answers. The answers
  may be of any type with a bitstring encoding, and the running time is polynomial in the length
  of the encoding of the input together with that history.
* A polynomial-space oracle machine (`PSPACEWithOracle`) is modeled by polynomial-time
  functions acting on configurations of polynomially bounded length, iterated exponentially
  many times (`spaceOracleRun`). Its queries are computed in polynomial time from such a
  configuration, so they are polynomially long: the query tape counts toward the space bound.
* `IPWithOracle`, `PPWithOracle`, `PPolyWithOracle`, `MAPromiseWithOracle` and
  `MAEXPWithOracle` follow the verifiers of `IP`, `PP`, `PPoly` and `MA` of
  `CSLibExt.Computability.Complexity.Classes` (for `MAEXPWithOracle`, with exponentially many
  coins and witness bits), computed in polynomial time with the oracle. `MIPWithOracle` uses the
  two-prover game `MIPGame`, modeled on `IPGame`, in which neither prover sees the other's
  messages. The verifier of `MAEXPWithOracle` reads a random string of exponential length, so it
  runs in exponential time and may ask exponentially long queries, while
  `NEXPWithOraclePolyQueries` allows only polynomially long queries.
* Boolean oracle circuits (`BoolOracleGate`) have input and constant gates, negations,
  conjunctions and disjunctions of fan-in two, and oracle gates of any fan-in; the size of a
  circuit counts its gates and its wires (`boolOracleCircuitSize`). A language has circuits of
  size $s$ (`SIZEWithOracle`) when it has such circuits on every input length from some length
  on.

Sources:

* Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*, draft of January
  2007, https://theory.cs.princeton.edu/complexity/book.pdf (oracle machines, space-bounded
  computation, Boolean and oracle circuits, advice, interactive proofs with one and two provers,
  Merlin–Arthur protocols and PP).
* Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach to
  Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*,
  2009, https://doi.org/10.1145/1536414.1536509 (Theorems 3.1 and 3.2: these classes relative
  to oracles consistent with arithmetic checkability).
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt (BitstringEncoding)
open MetaMathlibExt.BitstringEncoding (bitEncode)

/-! ### Polynomial-time functions relative to an oracle -/

/-- **Polynomial-time functions relative to an oracle.** Let $\alpha$, $\beta$ and $\gamma$ be types
with canonical bitstring encodings and let $O$ be an oracle answering each bitstring with an element
of $\gamma$. A function $F : \alpha \to \beta$ is computable in polynomial time with oracle $O$ (it
is in $\mathsf{FP}^O$) when there are polynomials $p$ and $q$ with natural-number coefficients and
polynomial-time computable functions $\mathrm{next}$ and $\mathrm{final}$ such that, for every
$a \in \alpha$, writing $x$ for the bitstring encoding of $a$, $F(a)$ is the output of the following
oracle machine on $x$. Starting from the empty history $h$, it runs $p(|x|)$ rounds; in each round
it computes the query $y = \mathrm{next}(x, h)$ from $x$ and the history $h$ of queries and answers
so far, and if $|y| \le q(|x|)$ it appends $(y, O(y))$ to $h$, while otherwise it skips all
remaining rounds. Finally it outputs $\mathrm{final}(x, h)$. Polynomial time for $\mathrm{next}$ and
$\mathrm{final}$ is with respect to the canonical bitstring encodings of their arguments, which
contain the answers of $O$.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definitions 3.6 and 3.7
(oracle Turing machines and $\mathsf{P}^O$), for functions, and for oracles whose answers lie in any
type with a bitstring encoding. -/
def IsPolyTimeWithOracle {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (O : List Bool → γ) (F : α → β) : Prop :=
  ∃ p q : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × γ) → List Bool,
    ∃ final : List Bool × List (List Bool × γ) → β,
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    ∀ a, F a = evalOracle (q.eval (bitEncode a).length) nextQ final O (bitEncode a)
      (p.eval (bitEncode a).length) []

/-- **Constant maps are polynomial-time relative to any oracle.** Let $\alpha$, $\beta$ and
$\gamma$ be types with canonical bitstring encodings, let $O$ be any oracle answering each bitstring
with an element of $\gamma$, and let $b \in \beta$. Then the constant map $a \mapsto b$ from
$\alpha$ to $\beta$ is in $\mathsf{FP}^O$: a machine that runs zero rounds, so asks $O$ nothing,
and outputs $b$ computes it.

Source: derived here, immediate from the definition of $\mathsf{FP}^O$. -/
theorem isPolyTimeWithOracle_const {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β]
    [BitstringEncoding γ] (O : List Bool → γ) (b : β) :
    IsPolyTimeWithOracle O (fun _ : α => b) :=
  ⟨0, 0, fun _ => [], fun _ => b, Cslib.Complexity.isPolyTime_const _,
    Cslib.Complexity.isPolyTime_const _, fun _ => by simp [evalOracle]⟩

/-! ### Polynomial space -/

/-- **Run of a space-bounded oracle machine.** Fix an oracle $O$ from bitstrings to booleans, a
length bound $s \in \mathbb{N}$, a query function $Q$, a step function $T$ and an input bitstring
$x$. The configuration $c_k$ after $k$ steps is defined by recursion on $k$: $c_0$ is the empty
bitstring, and $c_{k+1}$ is the bitstring formed by the first $s$ bits of
$T((x, c_k), O(Q(x, c_k)))$, or all of it if it has at most $s$ bits. So in each step the machine
asks $O$ the query $Q(x, c_k)$ and moves to the configuration that $T$ computes from $x$, $c_k$ and
the answer.

Source: modeled on the space-bounded oracle Turing machines of Sanjeev Arora and Boaz Barak,
*Computational Complexity: A Modern Approach*, draft of January 2007,
https://theory.cs.princeton.edu/complexity/book.pdf, Definitions 3.6 and 4.1, in which the cells of
the oracle tape, a read/write tape, count toward the space bound. -/
def spaceOracleRun (O : List Bool → Bool) (s : ℕ)
    (query : List Bool × List Bool → List Bool)
    (step : (List Bool × List Bool) × Bool → List Bool) (x : List Bool) : ℕ → List Bool
  | 0 => []
  | k + 1 =>
    let c := spaceOracleRun O s query step x k
    (step ((x, c), O (query (x, c)))).take s

/-- **Polynomial space relative to an oracle.** For a Boolean oracle $O$ on bitstrings, the class
$\mathsf{PSPACE}^O$ consists of the decision problems $L$ for which there are a polynomial $s$ with
natural-number coefficients and polynomial-time computable functions $Q$ (the query), $T$ (the step)
and $\mathrm{acc}$ (the decision) such that, for every bitstring $x$, $L(x)$ is true if and only if
$\mathrm{acc}(x, c)$ is true, where $c$ is the configuration after $2^{s(|x|)}$ steps of the
following machine. Its configurations are bitstrings, starting from the empty bitstring; in each
step, from the configuration $c'$ it asks $O$ the query $Q(x, c')$ and moves to the bitstring formed
by the first $s(|x|)$ bits of $T((x, c'), O(Q(x, c')))$, or all of it if it has at most $s(|x|)$
bits.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definitions 3.6, 4.1 and
4.5 (oracle Turing machines, space-bounded computation and $\mathsf{PSPACE}$), in which the cells of
the oracle tape count toward the space bound, so that queries are polynomially long. -/
def PSPACEWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ s : Polynomial ℕ,
    ∃ query : List Bool × List Bool → List Bool,
    ∃ step : (List Bool × List Bool) × Bool → List Bool,
    ∃ accept : List Bool × List Bool → Bool,
    IsPolyTime query ∧ IsPolyTime step ∧ IsPolyTime accept ∧
    ∀ x, L x = true ↔
      accept (x, spaceOracleRun O (s.eval x.length) query step x (2 ^ s.eval x.length)) = true}

/-! ### Interactive proofs -/

/-- **Interactive proofs relative to an oracle.** For a Boolean oracle $O$ on bitstrings, a decision
problem $L$ is in $\mathsf{IP}^O$ when there are polynomials $s$, $r$ and $q$ with natural-number
coefficients and functions $V_{\mathrm{msg}}$ (the verifier's message function) and
$V_{\mathrm{dec}}$ (its decision function), each sending a triple of a bitstring, a coin string and
a transcript to a bitstring or to a boolean and each computable in polynomial time with oracle $O$,
with the following property. For a bitstring $x$, a prover $P$ (an arbitrary function from
transcripts to bitstrings) and a coin string $c$, let $G(P, c)$ be the outcome of the
interactive-proof game with message length cap $q(|x|)$, verifier $V_{\mathrm{msg}}$ and
$V_{\mathrm{dec}}$, prover $P$, input $x$, coins $c$, $r(|x|)$ rounds and the empty initial
transcript: in each round the verifier sends $m = V_{\mathrm{msg}}(x, c, t)$ for the transcript $t$
so far, the prover replies $P(t')$ for $t'$ the transcript $t$ extended by $m$, the game ends with
outcome false if a message or a reply is longer than $q(|x|)$, and otherwise both are appended to
the transcript; after the last round the outcome is $V_{\mathrm{dec}}(x, c, t)$. Then for every
bitstring $x$: if $L(x)$ is true, some prover $P$ makes $G(P, c)$ true for at least $2/3$ of the
coin strings $c \in \{0,1\}^{s(|x|)}$; and if $L(x)$ is false, every prover $P$ makes $G(P, c)$ true
for at most $1/3$ of them.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definitions 3.6 and 8.5
(oracle Turing machines and $\mathsf{IP}$), with the verifier computing in polynomial time with the
oracle. -/
def IPWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ s r q : Polynomial ℕ,
    ∃ Vmsg : List Bool × List Bool × List (List Bool) → List Bool,
    ∃ Vdec : List Bool × List Bool × List (List Bool) → Bool,
    IsPolyTimeWithOracle O Vmsg ∧ IsPolyTimeWithOracle O Vdec ∧
    ∀ x,
      (L x = true →
        ∃ P : List (List Bool) → List Bool,
          3 * Set.ncard {coins : Fin (s.eval x.length) → Bool |
            IPGame (q.eval x.length) Vmsg Vdec P x (List.ofFn coins)
              (r.eval x.length) [] = true} ≥
            2 * 2 ^ (s.eval x.length)) ∧
      (L x = false →
        ∀ P : List (List Bool) → List Bool,
          3 * Set.ncard {coins : Fin (s.eval x.length) → Bool |
            IPGame (q.eval x.length) Vmsg Vdec P x (List.ofFn coins)
              (r.eval x.length) [] = true} ≤
            2 ^ (s.eval x.length))}

/-- **Two-prover interactive-proof game.** The game takes a length cap $c$, a verifier message
function $V_{\mathrm{msg}}$ returning a pair of bitstrings, a verifier decision function
$V_{\mathrm{dec}}$, two provers $P_1$ and $P_2$ mapping lists of bitstrings to bitstrings, an input
$x$, a coin string $\rho$, a number $k$ of rounds, the views $t_1$ and $t_2$ of the two provers and
the verifier's transcript $t$, and returns a Boolean outcome. If $k = 0$, the outcome is
$V_{\mathrm{dec}}(x, \rho, t)$. Otherwise the verifier computes
$(m_1, m_2) = V_{\mathrm{msg}}(x, \rho, t)$, and prover $i$ replies $a_i = P_i(t_i')$, where $t_i'$
is $t_i$ extended by $m_i$. If $m_1$, $m_2$, $a_1$ and $a_2$ all have length at most $c$, the
outcome is that of the game with $k - 1$ rounds, views $t_1$ extended by $m_1, a_1$ and $t_2$
extended by $m_2, a_2$, and transcript $t$ extended by $m_1, a_1, m_2, a_2$; otherwise the outcome
is false.

So each prover sees only the messages sent to it and its own replies, and never the verifier's
coins.

Source: the two-prover interaction of Sanjeev Arora and Boaz Barak, *Computational Complexity: A
Modern Approach*, draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf,
Section 8.8 (multiprover interactive proofs): the provers do not communicate, and in each round each
of them answers the query sent to it. -/
def MIPGame (cap : ℕ)
    (Vmsg : List Bool × List Bool × List (List Bool) → List Bool × List Bool)
    (Vdec : List Bool × List Bool × List (List Bool) → Bool)
    (P₁ P₂ : List (List Bool) → List Bool) (x coins : List Bool) :
    ℕ → List (List Bool) → List (List Bool) → List (List Bool) → Bool
  | 0, _, _, transcript => Vdec (x, coins, transcript)
  | rounds + 1, view₁, view₂, transcript =>
    let m := Vmsg (x, coins, transcript)
    let a₁ := P₁ (view₁ ++ [m.1])
    let a₂ := P₂ (view₂ ++ [m.2])
    if m.1.length ≤ cap ∧ m.2.length ≤ cap ∧ a₁.length ≤ cap ∧ a₂.length ≤ cap then
      MIPGame cap Vmsg Vdec P₁ P₂ x coins rounds (view₁ ++ [m.1, a₁]) (view₂ ++ [m.2, a₂])
        (transcript ++ [m.1, a₁, m.2, a₂])
    else false

/-- **Two-prover interactive proofs relative to an oracle.** For a Boolean oracle $O$ on bitstrings,
a decision problem $L$ is in $\mathsf{MIP}^O$ when there are polynomials $s$, $r$ and $q$ with
natural-number coefficients and functions $V_{\mathrm{msg}}$ (the verifier's message function,
returning one message for each prover) and $V_{\mathrm{dec}}$ (its decision function), each
computable in polynomial time with oracle $O$, with the following property. For a bitstring $x$,
provers $P_1$ and $P_2$ (arbitrary functions from lists of bitstrings to bitstrings) and a coin
string $c$, let $G(P_1, P_2, c)$ be the outcome of the two-prover game with length cap $q(|x|)$,
verifier $V_{\mathrm{msg}}$ and $V_{\mathrm{dec}}$, provers $P_1$ and $P_2$, input $x$, coins $c$,
$r(|x|)$ rounds, and empty views and transcript: in each round the verifier computes
$(m_1, m_2) = V_{\mathrm{msg}}(x, c, t)$ from the transcript $t$ of all messages and replies so far,
prover $i$ replies $P_i$ applied to its own view (the messages sent to it and its replies so far)
extended by $m_i$, the game ends with outcome false if a message or a reply is longer than $q(|x|)$,
and otherwise the messages and replies are appended to the views and to the transcript; after the
last round the outcome is $V_{\mathrm{dec}}(x, c, t)$. Then for every bitstring $x$: if $L(x)$ is
true, some provers $P_1$ and $P_2$ make $G(P_1, P_2, c)$ true for at least $2/3$ of the coin strings
$c \in \{0,1\}^{s(|x|)}$; and if $L(x)$ is false, all provers $P_1$ and $P_2$ make $G(P_1, P_2, c)$
true for at most $1/3$ of them.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Section 8.8 and
Definitions 3.6 and 8.5 (two-prover interactive proofs, oracle Turing machines and $\mathsf{IP}$),
with the verifier computing in polynomial time with the oracle. -/
def MIPWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ s r q : Polynomial ℕ,
    ∃ Vmsg : List Bool × List Bool × List (List Bool) → List Bool × List Bool,
    ∃ Vdec : List Bool × List Bool × List (List Bool) → Bool,
    IsPolyTimeWithOracle O Vmsg ∧ IsPolyTimeWithOracle O Vdec ∧
    ∀ x,
      (L x = true →
        ∃ P₁ P₂ : List (List Bool) → List Bool,
          3 * Set.ncard {coins : Fin (s.eval x.length) → Bool |
            MIPGame (q.eval x.length) Vmsg Vdec P₁ P₂ x (List.ofFn coins)
              (r.eval x.length) [] [] [] = true} ≥
            2 * 2 ^ (s.eval x.length)) ∧
      (L x = false →
        ∀ P₁ P₂ : List (List Bool) → List Bool,
          3 * Set.ncard {coins : Fin (s.eval x.length) → Bool |
            MIPGame (q.eval x.length) Vmsg Vdec P₁ P₂ x (List.ofFn coins)
              (r.eval x.length) [] [] [] = true} ≤
            2 ^ (s.eval x.length))}

/-! ### Counting, advice and Merlin–Arthur classes -/

/-- **Probabilistic polynomial time relative to an oracle.** For a Boolean oracle $O$ on bitstrings,
the class $\mathsf{PP}^O$ consists of the decision problems $L$ for which there are a polynomial $p$
with natural-number coefficients and a Boolean function $R$ on pairs of bitstrings, computable in
polynomial time with oracle $O$, such that for every bitstring $x$ and $r$ uniformly random among
the bitstrings of length $p(|x|)$, the probability that $R(x, r)$ is true is greater than $1/2$ if
$L(x)$ is true, and at most $1/2$ if $L(x)$ is false.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definition 3.6 and
Section 9.1.1 (oracle Turing machines and $\mathsf{PP}$), with the predicate computed in polynomial
time with the oracle; Section 9.1.1 accepts when at least half of the strings are accepted, where
this definition asks for more than half. -/
def PPWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ p : Polynomial ℕ, ∃ R : List Bool × List Bool → Bool, IsPolyTimeWithOracle O R ∧
    ∀ x,
      (L x = true →
        2 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} >
          2 ^ (p.eval x.length)) ∧
      (L x = false →
        2 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, List.ofFn r) = true} ≤
          2 ^ (p.eval x.length))}

/-- **Polynomial time with polynomial advice relative to an oracle.** For a Boolean oracle $O$ on
bitstrings, the class $\mathsf{P}^O/\mathrm{poly}$ consists of the decision problems $L$ for which
there are a polynomial $p$ with natural-number coefficients, bitstrings $a_0, a_1, a_2, \ldots$ with
$|a_n| \le p(n)$ for every $n$, and a Boolean function $R$ on pairs of bitstrings, computable in
polynomial time with oracle $O$, such that for every bitstring $x$, $L(x)$ is true if and only if
$R(x, a_{|x|})$ is true.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definitions 3.6 and 6.9
and Theorem 6.11 (oracle Turing machines, machines that take advice, and $\mathsf{P}/\mathrm{poly}$
as polynomial time with polynomial advice), with the machine computing in polynomial time with the
oracle. -/
def PPolyWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ p : Polynomial ℕ, ∃ advice : ℕ → List Bool,
    (∀ n, (advice n).length ≤ p.eval n) ∧
    ∃ R : List Bool × List Bool → Bool, IsPolyTimeWithOracle O R ∧
    ∀ x, L x ↔ R (x, advice x.length) = true}

/-- **Promise-MA relative to an oracle.** For a Boolean oracle $O$ on bitstrings, a pair
$(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ of sets of bitstrings is in promise-$\mathsf{MA}^O$ when
there are polynomials $p$ and $q$ with natural-number coefficients and a Boolean function $R$ on
triples $(x, w, r)$ of bitstrings, computable in polynomial time with oracle $O$, such that, with
$N_x(w)$ the number of strings $r$ of length $p(|x|)$ for which $R(x, w, r)$ is true: for every
$x \in \Pi_{\mathrm{yes}}$, some $w$ with $|w| \le q(|x|)$ satisfies
$3 N_x(w) \ge 2 \cdot 2^{p(|x|)}$; and for every $x \in \Pi_{\mathrm{no}}$, every $w$ with
$|w| \le q(|x|)$ satisfies $3 N_x(w) \le 2^{p(|x|)}$. No condition is imposed on bitstrings outside
$\Pi_{\mathrm{yes}} \cup \Pi_{\mathrm{no}}$.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definitions 3.6 and 8.7
(oracle Turing machines and $\mathsf{MA}$), with the verifier computing in polynomial time with the
oracle and the conditions imposed only on the inputs of a promise problem. -/
def MAPromiseWithOracle (O : List Bool → Bool) (Yes No : Set (List Bool)) : Prop :=
  ∃ p q : Polynomial ℕ, ∃ R : List Bool × List Bool × List Bool → Bool,
    IsPolyTimeWithOracle O R ∧
    (∀ x ∈ Yes, ∃ w : List Bool, w.length ≤ q.eval x.length ∧
      3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, w, List.ofFn r) = true} ≥
        2 * 2 ^ (p.eval x.length)) ∧
    (∀ x ∈ No, ∀ w : List Bool, w.length ≤ q.eval x.length →
      3 * Set.ncard {r : Fin (p.eval x.length) → Bool | R (x, w, List.ofFn r) = true} ≤
        2 ^ (p.eval x.length))

/-- **Merlin–Arthur exponential time relative to an oracle.** For a Boolean oracle $O$ on
bitstrings, a decision problem $L$ is in $\mathsf{MA}\text{-}\mathsf{EXP}^O$ when there are
polynomials $p$ and $q$ with natural-number coefficients and a Boolean function $R$ on triples
$(x, w, r)$ of bitstrings, computable in polynomial time with oracle $O$, such that, for every
bitstring $x$, with $N_x(w)$ the number of strings $r$ of length $2^{p(|x|)}$ for which $R(x, w, r)$
is true: if $L(x)$ is true, then some $w$ with $|w| \le 2^{q(|x|)}$ satisfies
$3 N_x(w) \ge 2 \cdot 2^{2^{p(|x|)}}$; and if $L(x)$ is false, then every $w$ with
$|w| \le 2^{q(|x|)}$ satisfies $3 N_x(w) \le 2^{2^{p(|x|)}}$. The running time of $R$ and the length
of its queries are polynomial in the length of $(x, w, r)$, which is at least $2^{p(|x|)}$.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Section 13.4.1
(the class $\mathsf{MA}_{\mathsf{EXP}}$, the analogue of $\mathsf{MA}$ whose verifier may run for
exponential time) and Definitions 3.6 and 8.7 (oracle Turing machines and $\mathsf{MA}$). -/
def MAEXPWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ p q : Polynomial ℕ, ∃ R : List Bool × List Bool × List Bool → Bool,
    IsPolyTimeWithOracle O R ∧
    ∀ x,
      (L x = true →
        ∃ w : List Bool, w.length ≤ 2 ^ q.eval x.length ∧
          3 * Set.ncard {r : Fin (2 ^ p.eval x.length) → Bool |
            R (x, w, List.ofFn r) = true} ≥ 2 * 2 ^ (2 ^ p.eval x.length)) ∧
      (L x = false →
        ∀ w : List Bool, w.length ≤ 2 ^ q.eval x.length →
          3 * Set.ncard {r : Fin (2 ^ p.eval x.length) → Bool |
            R (x, w, List.ofFn r) = true} ≤ 2 ^ (2 ^ p.eval x.length))}

/-! ### Nondeterministic exponential time with polynomial-length queries -/

/-- **Nondeterministic exponential time with polynomial-length queries.** For a Boolean oracle $O$
on bitstrings, the class $\mathsf{NEXP}^O[\mathrm{poly}]$ consists of the decision problems $L$ for
which there are polynomials $p$, $q$ and $c$ with natural-number coefficients and polynomial-time
computable functions $\mathrm{next}$ and $\mathrm{final}$ such that, for every bitstring $x$, $L(x)$
is true if and only if there is a bitstring $w$ of length $2^{p(|x|)}$ on which the following oracle
machine outputs true. Let $z$ be the bitstring encoding of the pair $(x, w)$. Starting from the
empty history $h$, the machine runs $2^{q(|x|)}$ rounds; in each round it computes the query
$y = \mathrm{next}(z, h)$, and if $|y| \le c(|x|)$ it appends $(y, O(y))$ to $h$, while otherwise it
skips all remaining rounds. Finally it outputs $\mathrm{final}(z, h)$. So every query to $O$ has
length at most $c(|x|)$.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definitions 2.24 and 3.6
($\mathsf{NEXP}$ and nondeterministic oracle Turing machines), with queries restricted to polynomial
length as in Russell Impagliazzo, Valentine Kabanets and Antonina Kolokolova, "An Axiomatic Approach
to Algebrization", *Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009)*, 2009,
https://doi.org/10.1145/1536414.1536509 (Theorem 3.2 (4) and the remark after it). -/
def NEXPWithOraclePolyQueries (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ p q c : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → Bool,
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    ∀ x, L x = true ↔ ∃ w : Fin (2 ^ p.eval x.length) → Bool,
      evalOracle (c.eval x.length) nextQ final O (bitEncode (x, List.ofFn w))
        (2 ^ q.eval x.length) [] = true}

/-! ### Boolean oracle circuits -/

/-- **Gates of a Boolean oracle circuit.** A gate of a Boolean oracle circuit on $n$ inputs is one
of: an input variable $x_i$ for some $i < n$; a Boolean constant; a negation gate with one
predecessor index; a conjunction gate or a disjunction gate with two predecessor indices; or an
oracle gate with a list of predecessor indices.

Predecessors are referred to by their positions in the circuit.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definition 6.1 (Boolean
circuits, with negations of fan-in one and conjunctions and disjunctions of fan-in two) and Chapter
16, Exercise 5 (oracle gates of unbounded fan-in), with constant gates added. -/
inductive BoolOracleGate (n : ℕ) where
  /-- The input variable $x_i$. -/
  | var : Fin n → BoolOracleGate n
  /-- A Boolean constant. -/
  | const : Bool → BoolOracleGate n
  /-- The negation of one earlier gate. -/
  | notGate : ℕ → BoolOracleGate n
  /-- The conjunction of two earlier gates. -/
  | andGate : ℕ → ℕ → BoolOracleGate n
  /-- The disjunction of two earlier gates. -/
  | orGate : ℕ → ℕ → BoolOracleGate n
  /-- The oracle applied to the bitstring of the values of a list of earlier gates. -/
  | queryGate : List ℕ → BoolOracleGate n

/-- **Value of a gate of a Boolean oracle circuit.** Let $O$ be an oracle from bitstrings to
booleans, $x \in \{0,1\}^n$ an input and $v = (v_0, \dots, v_{k-1})$ the values of the gates before
the gate, where $v_j$ is read as false for $j \ge k$. The value of an input gate $x_i$ is $x_i$, of
a constant $b$ is $b$, of a negation of $j$ is $\lnot v_j$, of a conjunction of $j$ and $j'$ is
$v_j \land v_{j'}$, of a disjunction of $j$ and $j'$ is $v_j \lor v_{j'}$, and of an oracle gate
with predecessors $j_1, \dots, j_m$ is $O(v_{j_1} v_{j_2} \cdots v_{j_m})$, the value of $O$ at the
bitstring of those values.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definition 6.1 and
Chapter 16, Exercise 5, where an oracle gate fed $q$ outputs $1$ exactly when $q$ is in the
oracle. -/
def BoolOracleGate.value {n : ℕ} (O : List Bool → Bool) (x : Fin n → Bool) (vs : List Bool) :
    BoolOracleGate n → Bool
  | var i => x i
  | const b => b
  | notGate a => !vs.getD a false
  | andGate a b => vs.getD a false && vs.getD b false
  | orGate a b => vs.getD a false || vs.getD b false
  | queryGate as => O (as.map fun a => vs.getD a false)

/-- **Cost of a gate of a Boolean oracle circuit.** The cost of a gate is one plus the number of its
inputs: $1$ for an input variable or a constant, $2$ for a negation, $3$ for a conjunction or a
disjunction, and $m + 1$ for an oracle gate with $m$ predecessor indices.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definition 6.1, where
the size of a circuit is its number of nodes; here every wire costs one as well. -/
def BoolOracleGate.cost {n : ℕ} : BoolOracleGate n → ℕ
  | var _ => 1
  | const _ => 1
  | notGate _ => 2
  | andGate _ _ => 3
  | orGate _ _ => 3
  | queryGate as => as.length + 1

/-- **Size of a Boolean oracle circuit.** The size of a Boolean oracle circuit, a list of gates, is
the sum of the costs of its gates, that is, its number of gates plus its number of wires, where an
oracle gate with $m$ predecessor indices has $m$ wires.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definition 6.1, where
the size of a circuit is its number of nodes; here its wires are counted too. -/
def boolOracleCircuitSize {n : ℕ} (C : List (BoolOracleGate n)) : ℕ :=
  (C.map BoolOracleGate.cost).sum

/-- **Gate values of a Boolean oracle circuit.** For an oracle $O$, a Boolean oracle circuit
$C = (g_0, \dots, g_{k-1})$ on $n$ inputs and an input $x \in \{0,1\}^n$, the gate values are
$(v_0, \dots, v_{k-1})$, where $v_j$ is the value of $g_j$ for $O$, $x$ and the earlier values
$(v_0, \dots, v_{j-1})$. In particular a gate referring to a position $j' \ge j$ reads the value
false there.

Source: the evaluation of a circuit node by node in topological order in Sanjeev Arora and Boaz
Barak, *Computational Complexity: A Modern Approach*, draft of January 2007,
https://theory.cs.princeton.edu/complexity/book.pdf, after Definition 6.1, with oracle gates as in
Chapter 16, Exercise 5. -/
def boolOracleCircuitValues {n : ℕ} (O : List Bool → Bool) (C : List (BoolOracleGate n))
    (x : Fin n → Bool) : List Bool :=
  C.foldl (fun vs g => vs ++ [g.value O x vs]) []

/-- **Output of a Boolean oracle circuit.** The output of a Boolean oracle circuit for an oracle $O$
and an input $x$ is the value of its last gate, and false for the empty circuit.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definition 6.1 and
Chapter 16, Exercise 5 (the output of an oracle circuit). -/
def boolOracleCircuitEval {n : ℕ} (O : List Bool → Bool) (C : List (BoolOracleGate n))
    (x : Fin n → Bool) : Bool :=
  (boolOracleCircuitValues O C x).getLastD false

/-- **Boolean oracle circuits of bounded size.** Let $O$ be an oracle from bitstrings to booleans,
$s : \mathbb{N} \to \mathbb{N}$ a size bound, and $\Pi_{\mathrm{yes}}$ and $\Pi_{\mathrm{no}}$ sets
of bitstrings. The pair $(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ has Boolean oracle circuits of
size $s$ when there is $N \in \mathbb{N}$ such that for every $n \ge N$ some Boolean oracle circuit
$C$ on $n$ inputs, of size at most $s(n)$, outputs true with oracle $O$ on every input
$x \in \{0,1\}^n$ in $\Pi_{\mathrm{yes}}$ and false on every input $x \in \{0,1\}^n$ in
$\Pi_{\mathrm{no}}$. Here the size of a circuit is its number of gates plus its number of wires; its
gates are input variables, constants, negations, conjunctions and disjunctions of two gates, and
oracle gates applying $O$ to the values of a list of gates, where a reference to a gate that does
not come earlier reads false.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definition 6.2 (circuit
families and $\mathrm{SIZE}$) and Chapter 16, Exercise 5 (oracle circuits), for promise problems,
with circuits required only from some input length on and size counting wires as well as gates. -/
def HasOracleCircuitsOfSize (O : List Bool → Bool) (s : ℕ → ℕ) (Yes No : Set (List Bool)) :
    Prop :=
  ∃ N, ∀ n ≥ N, ∃ C : List (BoolOracleGate n), boolOracleCircuitSize C ≤ s n ∧
    ∀ x : Fin n → Bool,
      (List.ofFn x ∈ Yes → boolOracleCircuitEval O C x = true) ∧
      (List.ofFn x ∈ No → boolOracleCircuitEval O C x = false)

/-- **Circuit size classes relative to an oracle.** For a Boolean oracle $O$ on bitstrings and
$s : \mathbb{N} \to \mathbb{N}$, the class $\mathrm{SIZE}^O(s)$ consists of the decision problems
$L$ for which there is $N \in \mathbb{N}$ such that for every $n \ge N$ some Boolean oracle circuit
$C$ on $n$ inputs, of size at most $s(n)$, computes $L$ on $\{0,1\}^n$ with oracle $O$: its output
on every $x \in \{0,1\}^n$ is $L(x)$. Here the size of a circuit is its number of gates plus its
number of wires; its gates are input variables, constants, negations, conjunctions and disjunctions
of two gates, and oracle gates applying $O$ to the values of a list of gates, where a reference to a
gate that does not come earlier reads false.

Source: adapted from Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
draft of January 2007, https://theory.cs.princeton.edu/complexity/book.pdf, Definition 6.2 (circuit
families and $\mathrm{SIZE}$) and Chapter 16, Exercise 5 (oracle circuits), with circuits required
only from some input length on and size counting wires as well as gates. -/
def SIZEWithOracle (O : List Bool → Bool) (s : ℕ → ℕ) : DecisionComplexityClass :=
  {L | HasOracleCircuitsOfSize O s {x | L x = true} {x | L x = false}}

end Cslib.Complexity.Classes
