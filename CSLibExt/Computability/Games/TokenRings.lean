/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Automata.Transducers.Sequential
public import CSLibExt.Logics.LTL.FormulaMap
public import Mathlib.Algebra.Group.End
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Filter.AtTopBot.Defs

set_option autoImplicit false

/-!
# Token rings and isomorphic and parameterized realizability

Distributed reactive systems after Jacobs and Bloem: architectures, implementations of their
processes, the composition of implementations and its satisfaction of LTL formulas,
asynchronous systems, token rings, parameterized token rings, parameterized specifications
(prenex indexed LTL sentences), and the isomorphic and parameterized realizability problems.

## Conventions

* An architecture with `k` system processes has the processes `Option (Fin k)`: `none` is the
  environment `env` and `some i` is the system process `i + 1` of the source, so the system
  processes are indexed by `Fin k`. On a ring the successor `i + 1` modulo `k` is
  `finRotate k i` and the predecessor `i - 1` is `(finRotate k).symm i`.
* LTL formulas over the variables `V` are read on ω-words of sets of true variables, with
  `Cslib.LTL.Word.Satisfies` and the valuation `fun σ v => v ∈ σ`.
* An implementation is a Moore machine (`Cslib.Automata.MooreMachine`) with input alphabet the
  input sets and output alphabet the output sets.

## Token rings

The source describes the token informally. With the same implementation, hence the same initial
state, at every process, the processes themselves cannot single out one token holder, so here
the token is part of the state of the ring (`TokenRing.IsRun`):
* initially the token is at process `1` (index `0`);
* in each step the environment schedules one system process `j`; if the holder `h` raises
  `send h` and `j` is the successor of `h`, then `h` is scheduled too and the token moves to `j`
  (a token-passing step, `TokenRing.PassesToken`);
* the only communication between system processes is the token: the output `send i` reaches the
  next process only while `i` holds the token (`TokenRing.deliveredLabel`).

These rules make the informal token rings of the source's Section 2.1 precise. The passing
condition and the initial holder are those of the source's encoding in Section 4.2; that
encoding schedules only the receiver in a token-passing step, whereas here the holder is
scheduled too, as Section 2.1's rule that an unscheduled process keeps its state requires. The
model has three consequences that the source's encoding avoids:
* the word of a run records the variables, not the holder, so specifications cannot mention the
  token (the source's encoding has a token variable `tok i` that specifications read);
* in `ParamTokenRing.ring` a process reads only its own scheduling variable, so a sender takes
  the same transition in a token-passing step as when it is scheduled alone, and cannot tell
  that it passed the token;
* a process without the token may raise `send i` (it is not delivered), and copies of one
  implementation start in the same state, so at time `0` every process raises its token output
  if the initial holder does.

An implementation has fair token passing (`TokenRing.FairTokenPassing`) when, in every run in
which every system process is scheduled infinitely often, the token is passed infinitely often.
The source uses this notion without defining it; the definition is chosen here.

## Main definitions

* `Architecture`, `Implementation`, `Implementation.IsFinite`.
* `Architecture.label`, `Architecture.step`, `Architecture.IsRun`, `Architecture.Satisfies`:
  composition and satisfaction.
* `AsyncArchitecture`, `Implementation.KeepsState`, `AsyncArchitecture.IsAsynchronous`.
* `TokenRing`, `TokenRing.IsRun`, `TokenRing.Satisfies`, `TokenRing.FairTokenPassing`.
* `IsoCopies`, `IsoCopies.copy`, `IsoCopies.IsomorphicallyRealizable`.
* `ParamSpec`, `ParamSpec.Satisfies` and the forms `ParamSpec.forallOne`,
  `ParamSpec.forallSucc`, `ParamSpec.forallNe`, `ParamSpec.forallSuccNe`.
* `ParamTokenRing`, `ParamTokenRing.ring`, `ParamTokenRing.copies`,
  `ParamTokenRing.SatisfiesAt`, `ParamTokenRing.FairTokenPassing`,
  `ParamTokenRing.IsomorphicallyRealizableAt`, `ParamTokenRing.ParameterizedRealizable`.

## References

* S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer Science*
  10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
  arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
  systems, token rings), Section 3.1 (parameterized token rings and specifications, isomorphic
  and parameterized synthesis), Theorem 3.2 (Emerson and Namjoshi), Corollary 3.3, Section 4.2
  (adaption to token rings) and Section 5.1 (token-passing networks).
-/

@[expose] public section

namespace Cslib.ReactiveSynthesis

open Cslib.LTL Filter

universe u v w

/-- **Architectures.** An architecture $(P, env, V, I, O)$ with $k$ system processes has the
processes $P = \{env, 1, \dots, k\}$, represented by `Option (Fin k)` (`none` is $env$ and
`some i` is the system process $i + 1$), a type $V$ of Boolean variables, an input set
$I_i \subseteq V$ for each system process $i$ (`inputs i`) and an output set $O_p \subseteq V$
for each process $p \in P$ (`outputs p`), such that the $O_p$ partition $V$: every variable
lies in exactly one $O_p$ (the sets are pairwise disjoint and cover $V$; some may be empty).

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
structure Architecture (k : ℕ) (V : Type u) where
  /-- The input set $I_i$ of the system process `i`. -/
  inputs : Fin k → Set V
  /-- The output set $O_p$ of the process `p`; `none` is the environment. -/
  outputs : Option (Fin k) → Set V
  /-- Every variable is an output of exactly one process. -/
  existsUnique_mem_outputs : ∀ v : V, ∃! p : Option (Fin k), v ∈ outputs p

/-- **Implementations.** An implementation of a process with input set $I$ (the type `In`) and
output set $O$ (the type `Out`) is a labeled transition system $(T, t, \delta, o)$: a set $T$ of
states (the type `State`), an initial state $t \in T$ (`start`), a transition function
$\delta : T \times 2^{I} \to T$ (`step`) and a labeling $o : T \to 2^{O}$ (`out`); that is, a
Moore machine (`Cslib.Automata.MooreMachine`) with input alphabet $2^I$ and output alphabet
$2^O$. The implementation of the system process $i$ of an architecture has `In = I_i` and
`Out = O_i`.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
abbrev Implementation (State : Type u) (In : Type v) (Out : Type w) :=
  Cslib.Automata.MooreMachine State (Set In) (Set Out)

namespace Implementation

/-- **Finite implementations.** An implementation $(T, t, \delta, o)$ is finite when its set
$T$ of states is finite.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
def IsFinite {State : Type u} {In : Type v} {Out : Type w}
    (_M : Implementation State In Out) : Prop :=
  Finite State

/-- **Keeping the state when unscheduled.** An implementation $(T, t, \delta, o)$ with input
set $I$ keeps its state when the input $s \in I$ is false if $\delta(x, U) = x$ for every state
$x \in T$ and every $U \subseteq I$ with $s \notin U$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
def KeepsState {State : Type u} {In : Type v} {Out : Type w}
    (M : Implementation State In Out) (s : In) : Prop :=
  ∀ (x : State) (U : Set In), s ∉ U → M.step x U = x

end Implementation

namespace Architecture

/-- **Labeling of a composition.** For implementations $M_i = (T_i, t_i, \delta_i, o_i)$ of the
system processes $i$ of an architecture and a global state $x = (x_i)_i \in \prod_i T_i$, the
label of $x$ is the set $o(x) = \bigcup_i o_i(x_i) \subseteq V$ of the outputs of the system
processes that are true in $x$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
def label {k : ℕ} {V : Type u} (A : Architecture k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (A.inputs i) (A.outputs (some i)))
    (x : (i : Fin k) → T i) : Set V :=
  ⋃ i, Subtype.val '' (M i).out (x i)

/-- **Transition of a composition.** The composition of implementations
$M_i = (T_i, t_i, \delta_i, o_i)$ of the system processes of an architecture moves every
process by its own transition function on its inputs, reading the outputs of the system
processes from the current global state $x$: for the set $e \subseteq V$ of true environment
outputs, the successor of $x$ is $\delta(x, e)$ with
$\delta(x, e)_i = \delta_i(x_i, (o(x) \cup e) \cap I_i)$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
def step {k : ℕ} {V : Type u} (A : Architecture k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (A.inputs i) (A.outputs (some i)))
    (x : (i : Fin k) → T i) (e : Set V) : (i : Fin k) → T i :=
  fun i => (M i).step (x i) (Subtype.val ⁻¹' (A.label M x ∪ e))

/-- **Runs of a composition.** A run of the composition of implementations $M_i$ of the system
processes of an architecture, under a sequence $(e_t)_{t \in \mathbb{N}}$ of environment
outputs, is a sequence $(x_t)_{t \in \mathbb{N}}$ of global states with $x_0 = (t_i)_i$ the
initial states, $e_t \subseteq O_{env}$ and $x_{t+1} = \delta(x_t, e_t)$ for every $t$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
structure IsRun {k : ℕ} {V : Type u} (A : Architecture k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (A.inputs i) (A.outputs (some i)))
    (x : ℕ → (i : Fin k) → T i) (e : ℕ → Set V) : Prop where
  /-- The run starts in the initial states. -/
  init_eq : x 0 = fun i => (M i).start
  /-- The environment sets only its own outputs. -/
  env_subset : ∀ t, e t ⊆ A.outputs none
  /-- Every step is a transition of the composition. -/
  step_eq : ∀ t, x (t + 1) = A.step M (x t) (e t)

/-- **The word of a run.** The run $(x_t)_t$ under environment outputs $(e_t)_t$ produces the
ω-word $t \mapsto o(x_t) \cup e_t$ of sets of true variables.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
def trace {k : ℕ} {V : Type u} (A : Architecture k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (A.inputs i) (A.outputs (some i)))
    (x : ℕ → (i : Fin k) → T i) (e : ℕ → Set V) : ωSequence (Set V) :=
  ⟨fun t => A.label M (x t) ∪ e t⟩

/-- **Satisfaction of an LTL formula by a composition.** The composition of implementations
$M_i$ of the system processes of an architecture satisfies an LTL formula $\varphi$ over $V$
when every run, under every sequence of environment outputs, produces a model of $\varphi$:
for all $(x_t)_t$ and $(e_t)_t$ forming a run, the word $t \mapsto o(x_t) \cup e_t$ satisfies
$\varphi$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
def Satisfies {k : ℕ} {V : Type u} (A : Architecture k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (A.inputs i) (A.outputs (some i)))
    (φ : Formula V) : Prop :=
  ∀ (x : ℕ → (i : Fin k) → T i) (e : ℕ → Set V), A.IsRun M x e →
    Word.Satisfies (fun σ v => v ∈ σ) (A.trace M x e) φ

end Architecture

/-- **Asynchronous architectures.** An asynchronous architecture is an architecture in which
the environment also sets a scheduling variable $s_i$ for each system process $i$, distinct for
distinct processes: $s_i \in O_{env}$, $s_i \in I_i$, and $s_i \ne s_j$ for $i \ne j$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
structure AsyncArchitecture (k : ℕ) (V : Type u) extends Architecture k V where
  /-- The scheduling variable $s_i$ of the system process `i`. -/
  sched : Fin k → V
  /-- Scheduling variables are outputs of the environment. -/
  sched_mem_outputs : ∀ i, sched i ∈ outputs none
  /-- The scheduling variable of a process is one of its inputs. -/
  sched_mem_inputs : ∀ i, sched i ∈ inputs i
  /-- Distinct processes have distinct scheduling variables. -/
  sched_injective : Function.Injective sched

/-- **Asynchronous systems.** Implementations $M_i$ of the system processes of an asynchronous
architecture form an asynchronous system when every process $i$ keeps its state in steps in
which $s_i$ is false: $\delta_i(x, U) = x$ for every state $x$ and every $U \subseteq I_i$ with
$s_i \notin U$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
def AsyncArchitecture.IsAsynchronous {k : ℕ} {V : Type u} (A : AsyncArchitecture k V)
    {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (A.inputs i) (A.outputs (some i))) : Prop :=
  ∀ i, (M i).KeepsState ⟨A.sched i, A.sched_mem_inputs i⟩

/-- **Token rings.** A token ring with $k$ system processes is an asynchronous architecture
with an output $\mathit{send}_i \in O_i \cap I_{i+1}$ for each system process $i$, indices
taken modulo $k$ (`finRotate k i` is $i + 1$), such that the only communication between
system processes is the token: if $i \ne j$ and a variable $v \in O_i$ is an input of $j$, then
$j = i + 1$ and $v = \mathit{send}_i$. The token-passing discipline of the runs is
`TokenRing.IsRun`.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
structure TokenRing (k : ℕ) (V : Type u) extends AsyncArchitecture k V where
  /-- The token-passing output $\mathit{send}_i$ of the system process `i`. -/
  send : Fin k → V
  /-- The output $\mathit{send}_i$ belongs to process `i`. -/
  send_mem_outputs : ∀ i, send i ∈ outputs (some i)
  /-- The output $\mathit{send}_i$ is an input of the next process. -/
  send_mem_inputs : ∀ i, send i ∈ inputs (finRotate k i)
  /-- Distinct system processes share no variable other than the token. -/
  eq_send_of_mem_inputs : ∀ i j : Fin k, i ≠ j → ∀ v ∈ outputs (some i), v ∈ inputs j →
    j = finRotate k i ∧ v = send i

namespace TokenRing

/-- **Delivered outputs in a token ring.** For implementations $M_i$ of the system processes of
a token ring, a global state $x$ and a token holder $h$, the delivered outputs are the outputs
$o(x)$ of the system processes except the outputs $\mathit{send}_i$ of the processes $i \ne h$
that do not hold the token: $o(x) \setminus \{\mathit{send}_i \mid i \ne h\}$.

This makes precise the rule of the source's Section 2.1 that only the holder can pass the token.
Here a process without the token may raise $\mathit{send}_i$, but it is not delivered; the
source's encoding in Section 4.2 instead forbids a process without the token to raise it.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings) and Section 4.2 (adaption to token rings). -/
def deliveredLabel {k : ℕ} {V : Type u} (R : TokenRing k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (R.inputs i) (R.outputs (some i)))
    (x : (i : Fin k) → T i) (h : Fin k) : Set V :=
  R.toArchitecture.label M x \ {v | ∃ i, i ≠ h ∧ v = R.send i}

/-- **Transition of a token ring.** For implementations $M_i$ of the system processes of a
token ring, a global state $x$, a token holder $h$ and an environment output $e$, every process
moves by its own transition function on its inputs, reading the delivered outputs $d(x, h)$
(`deliveredLabel`): the successor state has the components
$\delta_i(x_i, (d(x, h) \cup e) \cap I_i)$.

This makes the composition of the source's Section 2.1 precise for token rings, with the
delivered outputs in place of $o(x)$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings). -/
def step {k : ℕ} {V : Type u} (R : TokenRing k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (R.inputs i) (R.outputs (some i)))
    (x : (i : Fin k) → T i) (h : Fin k) (e : Set V) : (i : Fin k) → T i :=
  fun i => (M i).step (x i) (Subtype.val ⁻¹' (R.deliveredLabel M x h ∪ e))

/-- **Token-passing steps.** In a token ring, the step from a global state $x$ with token
holder $h$ under an environment output $e$ passes the token when $h$ raises
$\mathit{send}_h$ and the next process $h + 1$ is scheduled: $\mathit{send}_h \in o(x)$ and
$s_{h+1} \in e$.

This makes precise the token passing of the source's Section 2.1; the condition is that of the
source's encoding in Section 4.2: if process $i$ wants to send the token and process $i + 1$ is
scheduled, then process $i + 1$ has the token in the next state.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings) and Section 4.2 (adaption to token rings). -/
def PassesToken {k : ℕ} {V : Type u} (R : TokenRing k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (R.inputs i) (R.outputs (some i)))
    (x : (i : Fin k) → T i) (h : Fin k) (e : Set V) : Prop :=
  R.send h ∈ R.toArchitecture.label M x ∧ R.sched (finRotate k h) ∈ e

/-- **Scheduling in a token ring.** In a token ring, an environment output $e$ is admissible at
a global state $x$ with token holder $h$ when it schedules one system process $j$, and also $h$
in a token-passing step: there is $j$ such that for every system process $i$, $s_i \in e$ if
and only if $i = j$, or $i = h$, $\mathit{send}_h \in o(x)$ and $j = h + 1$.

This makes precise the rule of the source's Section 2.1 that in every step only one system
process changes its state, except in token-passing steps, in which both processes involved
change their state: as a process keeps its state in steps in which its scheduling variable is
false, the holder is scheduled too in a token-passing step. The source's encoding in Section 4.2
instead schedules only the receiver and lets the sender move as an exception. Every step
schedules a system process, as in that encoding, which schedules exactly one system process with
the environment; Section 2.1's rule that only one system process may change its state also
admits steps that schedule none.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings) and Section 4.2 (adaption to token rings). -/
def Admissible {k : ℕ} {V : Type u} (R : TokenRing k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (R.inputs i) (R.outputs (some i)))
    (x : (i : Fin k) → T i) (h : Fin k) (e : Set V) : Prop :=
  ∃ j : Fin k, ∀ i : Fin k, R.sched i ∈ e ↔
    (i = j ∨ (i = h ∧ R.send h ∈ R.toArchitecture.label M x ∧ finRotate k h = j))

/-- **Runs of a token ring.** A run of implementations $M_i$ of the system processes of a token
ring consists of global states $(x_t)_t$, token holders $(h_t)_t$ and environment outputs
$(e_t)_t$ with: $x_0 = (t_i)_i$ the initial states; $h_0$ the process $1$ (index $0$);
$e_t \subseteq O_{env}$ admissible at $(x_t, h_t)$ (`Admissible`); $x_{t+1}$ the transition
of $x_t$ with holder $h_t$ under $e_t$ (`step`); and $h_{t+1} = h_t + 1$ if the step passes the
token (`PassesToken`), $h_{t+1} = h_t$ otherwise.

This makes the token rings of the source's Section 2.1 precise: the token is part of the run,
not of the states of the processes. That it starts at process $1$ is the source's assumption,
without loss of generality, in its encoding of Section 4.2.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings) and Section 4.2 (adaption to token rings). -/
structure IsRun {k : ℕ} {V : Type u} (R : TokenRing k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (R.inputs i) (R.outputs (some i)))
    (x : ℕ → (i : Fin k) → T i) (h : ℕ → Fin k) (e : ℕ → Set V) : Prop where
  /-- The run starts in the initial states. -/
  init_eq : x 0 = fun i => (M i).start
  /-- The token starts at process `1`, of index `0`. -/
  holder_zero : (h 0).val = 0
  /-- The environment sets only its own outputs. -/
  env_subset : ∀ t, e t ⊆ R.outputs none
  /-- Every step obeys the scheduling discipline. -/
  admissible : ∀ t, R.Admissible M (x t) (h t) (e t)
  /-- Every step is a transition of the token ring. -/
  step_eq : ∀ t, x (t + 1) = R.step M (x t) (h t) (e t)
  /-- A token-passing step moves the token to the next process. -/
  holder_pass : ∀ t, R.PassesToken M (x t) (h t) (e t) → h (t + 1) = finRotate k (h t)
  /-- Any other step leaves the token in place. -/
  holder_keep : ∀ t, ¬ R.PassesToken M (x t) (h t) (e t) → h (t + 1) = h t

/-- **Satisfaction of an LTL formula by a token ring.** Implementations $M_i$ of the system
processes of a token ring satisfy an LTL formula $\varphi$ over $V$ when the word
$t \mapsto o(x_t) \cup e_t$ of every run (`IsRun`) satisfies $\varphi$.

The word records only the variables, not the token holders $h_t$, so a formula over $V$ cannot
mention the token; the source's encoding in Section 4.2 instead has a token variable
$\mathit{tok}_i$ that specifications read.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 2.1 (architectures, implementations, composition, asynchronous
systems, token rings) and Section 4.2 (adaption to token rings). -/
def Satisfies {k : ℕ} {V : Type u} (R : TokenRing k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (R.inputs i) (R.outputs (some i)))
    (φ : Formula V) : Prop :=
  ∀ (x : ℕ → (i : Fin k) → T i) (h : ℕ → Fin k) (e : ℕ → Set V), R.IsRun M x h e →
    Word.Satisfies (fun σ v => v ∈ σ) (R.toArchitecture.trace M x e) φ

/-- **Fair token passing.** Implementations $M_i$ of the system processes of a token ring have
fair token passing when in every run (`IsRun`) in which every scheduling variable $s_j$ is true
infinitely often, infinitely many steps pass the token (`PassesToken`).

The source uses fair token passing in Theorem 3.2 without defining it, and the definition is
chosen here. The source's Section 5.1 glosses it, for token-passing networks, as every process
receiving the token infinitely often in every execution, and its Section 5.3 writes it, for
networks, as $\mathit{fair\_token} \equiv \forall i.\ \mathbf{G}\mathbf{F}\,\mathit{tok}_i$; in a
ring, passing the token infinitely often is the same as every process receiving it infinitely
often, and here only the runs that schedule every process infinitely often count. The source's
Section 4.2, which notes that fair token passing necessitates fair scheduling, instead adds
$\forall i.\,\mathit{fair\_scheduling} \to \mathbf{G}(\mathit{tok}_i \to \mathbf{F}\mathit{send}_i)$
to the specification.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Theorem 3.2 (Emerson and Namjoshi), Corollary 3.3, Section 4.2
(adaption to token rings), Section 5.1 (token-passing networks) and Section 5.3 (parameterized
synthesis in token networks). -/
def FairTokenPassing {k : ℕ} {V : Type u} (R : TokenRing k V) {T : Fin k → Type v}
    (M : (i : Fin k) → Implementation (T i) (R.inputs i) (R.outputs (some i))) : Prop :=
  ∀ (x : ℕ → (i : Fin k) → T i) (h : ℕ → Fin k) (e : ℕ → Set V), R.IsRun M x h e →
    (∀ j, ∃ᶠ t in atTop, R.sched j ∈ e t) → ∃ᶠ t in atTop, R.PassesToken M (x t) (h t) (e t)

end TokenRing

/-- **Isomorphic processes.** Isomorphic copies of an input set $I$ (the type `In`) and an
output set $O$ (the type `Out`) at the system processes of an architecture are, for each system
process $i$, injections $I \to V$ and $O \to V$ with ranges $I_i$ and $O_i$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
structure IsoCopies {k : ℕ} {V : Type u} (A : Architecture k V) (In Out : Type u) where
  /-- The copy at process `i` of the input set. -/
  inCopy : Fin k → In → V
  /-- The copy at process `i` of the output set. -/
  outCopy : Fin k → Out → V
  /-- The input copies are injective. -/
  inCopy_injective : ∀ i, Function.Injective (inCopy i)
  /-- The output copies are injective. -/
  outCopy_injective : ∀ i, Function.Injective (outCopy i)
  /-- The copy at process `i` of the input set is $I_i$. -/
  range_inCopy : ∀ i, Set.range (inCopy i) = A.inputs i
  /-- The copy at process `i` of the output set is $O_i$. -/
  range_outCopy : ∀ i, Set.range (outCopy i) = A.outputs (some i)

namespace IsoCopies

/-- **The same implementation at a process.** Given isomorphic copies $c_i : I \to I_i$ and
$d_i : O \to O_i$ and an implementation $(T, t, \delta, o)$ with input set $I$ and output set
$O$, its copy at the system process $i$ is $(T, t, \delta', o')$ with
$\delta'(x, U) = \delta(x, c_i^{-1}(U))$ for $U \subseteq I_i$ and $o'(x) = d_i(o(x))$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def copy {k : ℕ} {V : Type u} {A : Architecture k V} {In Out : Type u} (C : IsoCopies A In Out)
    {S : Type v} (M : Implementation S In Out) (i : Fin k) :
    Implementation S (A.inputs i) (A.outputs (some i)) where
  step x U := M.step x (C.inCopy i ⁻¹' (Subtype.val '' U))
  out x := Subtype.val ⁻¹' (C.outCopy i '' M.out x)
  start := M.start

/-- **Isomorphic realizability.** For an architecture with isomorphic copies of an input set
$I$ and an output set $O$ at its system processes, an LTL formula $\varphi$ over $V$ is
isomorphically realizable when one implementation $\mathcal{T}$ with input set $I$ and output
set $O$ exists such that the composition $(\mathcal{T}, \dots, \mathcal{T})$, the copy of
$\mathcal{T}$ at every system process, satisfies $\varphi$ (`Architecture.Satisfies`).

This uses the synchronous composition, with neither the token discipline nor asynchrony; for the
token rings $\Pi(n)$, isomorphic realizability is `ParamTokenRing.IsomorphicallyRealizableAt`.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def IsomorphicallyRealizable {k : ℕ} {V : Type u} {A : Architecture k V} {In Out : Type u}
    (C : IsoCopies A In Out) (φ : Formula V) : Prop :=
  ∃ (S : Type u) (M : Implementation S In Out), A.Satisfies (C.copy M) φ

end IsoCopies

/-- **Quantifiers of indexed LTL.** The universal quantifier $\forall$ (`all`) and the
existential quantifier $\exists$ (`ex`) over indices.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
inductive Quantifier
  | all
  | ex
  deriving DecidableEq

/-- **Index terms.** An index term over the index variables $x_0, \dots, x_{m-1}$ is
$x + c$ for an index variable $x$ (`var`) and an integer offset $c$ (`offset`), read modulo
the size of the ring.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
structure IndexTerm (m : ℕ) where
  /-- The index variable. -/
  var : Fin m
  /-- The offset added to it. -/
  offset : ℤ

/-- **Value of an index term.** In a ring of size $n$, under an assignment
$\nu : \{x_0, \dots, x_{m-1}\} \to \{0, \dots, n - 1\}$, the term $x + c$ has the value
$\nu(x) + c$ modulo $n$: the image of $\nu(x)$ under the $c$-th power of the rotation
$i \mapsto i + 1$ (`finRotate n`).

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def IndexTerm.eval {m n : ℕ} (t : IndexTerm m) (ν : Fin m → Fin n) : Fin n :=
  (finRotate n ^ t.offset) (ν t.var)

/-- **Atoms of indexed LTL.** An atom over the template variables `Name` and the index
variables $x_0, \dots, x_{m-1}$ is an indexed variable $a_t$ for $a \in$ `Name` and an index
term $t$ (`var a t`), or an equality $t = t'$ of index terms (`eq t t'`).

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
inductive IndexedAtom (Name : Type u) (m : ℕ) : Type u
  | var (a : Name) (t : IndexTerm m)
  | eq (t t' : IndexTerm m)

/-- **Truth of an indexed atom.** In a ring of size $n$, under an assignment $\nu$ of indices to
the index variables, at a letter $\sigma$ (a set of indexed variables $(a, i)$, $i < n$), the
atom $a_t$ holds when $(a, \nu(t)) \in \sigma$ and the atom $t = t'$ holds when
$\nu(t) = \nu(t')$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def IndexedAtom.Holds {Name : Type u} {m n : ℕ} (ν : Fin m → Fin n)
    (σ : Set (Name × Fin n)) : IndexedAtom Name m → Prop
  | .var a t => (a, t.eval ν) ∈ σ
  | .eq t t' => t.eval ν = t'.eval ν

/-- **Truth of a quantifier prefix.** For a ring of size $n$, a prefix $Q_0 x_0 \dots
Q_{m-1} x_{m-1}$ and a property $P$ of assignments $\nu$ of indices in
$\{0, \dots, n - 1\}$ to $x_0, \dots, x_{m-1}$, the prefix holds of $P$ when
$Q_0 i_0 \dots Q_{m-1} i_{m-1}.\ P(x_l \mapsto i_l)$, where each $Q_l$ ranges over
$\{0, \dots, n - 1\}$; the empty prefix holds of $P$ when $P$ holds of the empty assignment.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def Quantifier.PrefixHolds {n : ℕ} :
    (qs : List Quantifier) → ((Fin qs.length → Fin n) → Prop) → Prop
  | [], P => P Fin.elim0
  | .all :: qs, P => ∀ i : Fin n, PrefixHolds qs fun ν => P (Fin.cons i ν)
  | .ex :: qs, P => ∃ i : Fin n, PrefixHolds qs fun ν => P (Fin.cons i ν)

/-- **Parameterized specifications.** A parameterized specification over the template variables
`Name` is a prenex indexed LTL sentence $Q_0 x_0 \dots Q_{m-1} x_{m-1}.\ \psi$: a list of
quantifiers $Q_l \in \{\forall, \exists\}$, the $l$-th binding the index variable $x_l$, and an
LTL formula $\psi$ (the matrix) whose atoms are indexed atoms over $x_0, \dots, x_{m-1}$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
structure ParamSpec (Name : Type u) where
  /-- The quantifier prefix; the `l`-th quantifier binds the index variable `l`. -/
  quantifiers : List Quantifier
  /-- The LTL matrix. -/
  matrix : Formula (IndexedAtom Name quantifiers.length)

namespace ParamSpec

/-- **Satisfaction of a parameterized specification by a word.** For a ring of size $n$, an
ω-word $w$ of sets of indexed variables $(a, i)$, $i < n$, satisfies
$Q_0 x_0 \dots Q_{m-1} x_{m-1}.\ \psi$ when the prefix holds of the assignments $\nu$ under
which $w$ satisfies $\psi$, an atom $a_t$ holding at a letter $\sigma$ when
$(a, \nu(t)) \in \sigma$ and an atom $t = t'$ when $\nu(t) = \nu(t')$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def Satisfies {Name : Type u} {n : ℕ} (Φ : ParamSpec Name)
    (w : ωSequence (Set (Name × Fin n))) : Prop :=
  Quantifier.PrefixHolds Φ.quantifiers fun ν =>
    Word.Satisfies (fun σ a => IndexedAtom.Holds ν σ a) w Φ.matrix

/-- **Form (a): $\forall i.\ \varphi(i)$.** For an LTL formula $\varphi$ over the template
variables, the parameterized specification $\forall x_0.\ \varphi(x_0)$, where $\varphi(x_0)$
replaces every atom $a$ by the indexed variable $a_{x_0}$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis), Theorem 3.2 (Emerson and Namjoshi) and Corollary 3.3. -/
def forallOne {Name : Type u} (φ : Formula Name) : ParamSpec Name where
  quantifiers := [.all]
  matrix := (φ.map fun a => .var a ⟨0, 0⟩ : Formula (IndexedAtom Name 1))

/-- **Form (b): $\forall i.\ \varphi(i, i + 1)$.** For an LTL formula $\varphi$ over pairs
$(a, s)$ of a template variable $a$ and a slot $s \in \{0, 1\}$, the parameterized
specification $\forall x_0.\ \varphi(x_0, x_0 + 1)$, where the atom $(a, 0)$ becomes
$a_{x_0}$ and the atom $(a, 1)$ becomes $a_{x_0 + 1}$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis), Theorem 3.2 (Emerson and Namjoshi) and Corollary 3.3. -/
def forallSucc {Name : Type u} (φ : Formula (Name × Fin 2)) : ParamSpec Name where
  quantifiers := [.all]
  matrix := (φ.map fun a => .var a.1 ⟨0, (a.2.val : ℤ)⟩ : Formula (IndexedAtom Name 1))

/-- **Form (c): $\forall i \ne j.\ \varphi(i, j)$.** For an LTL formula $\varphi$ over pairs
$(a, s)$ of a template variable $a$ and a slot $s \in \{0, 1\}$, the parameterized
specification $\forall x_0\, \forall x_1.\ \neg (x_0 = x_1) \to \varphi(x_0, x_1)$, where the
atom $(a, 0)$ becomes $a_{x_0}$ and the atom $(a, 1)$ becomes $a_{x_1}$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis), Theorem 3.2 (Emerson and Namjoshi) and Corollary 3.3. -/
def forallNe {Name : Type u} (φ : Formula (Name × Fin 2)) : ParamSpec Name where
  quantifiers := [.all, .all]
  matrix := (Formula.imp (.not (.atom (.eq ⟨0, 0⟩ ⟨1, 0⟩)))
    (φ.map fun a => .var a.1 ⟨a.2, 0⟩) : Formula (IndexedAtom Name 2))

/-- **Form (d): $\forall i \ne j.\ \varphi(i, i + 1, j)$.** For an LTL formula $\varphi$ over
pairs $(a, s)$ of a template variable $a$ and a slot $s \in \{0, 1, 2\}$, the parameterized
specification $\forall x_0\, \forall x_1.\ \neg (x_0 = x_1) \to \varphi(x_0, x_0 + 1, x_1)$,
where the atoms $(a, 0)$, $(a, 1)$ and $(a, 2)$ become $a_{x_0}$, $a_{x_0 + 1}$ and $a_{x_1}$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis), Theorem 3.2 (Emerson and Namjoshi) and Corollary 3.3. -/
def forallSuccNe {Name : Type u} (φ : Formula (Name × Fin 3)) : ParamSpec Name where
  quantifiers := [.all, .all]
  matrix := (Formula.imp (.not (.atom (.eq ⟨0, 0⟩ ⟨1, 0⟩)))
    (φ.map fun a => .var a.1 (![⟨0, 0⟩, ⟨0, 1⟩, ⟨1, 0⟩] a.2)) :
      Formula (IndexedAtom Name 2))

end ParamSpec

/-- **Parameterized token rings.** A parameterized token ring is given by a type `E` of names
of environment outputs, a type `O` of names of system outputs with the token output
$\mathit{send} \in O$, the set `envIn` $\subseteq E$ of environment outputs that a process
reads, indexed by its own index, and the scheduling variable $s \in$ `envIn`. Its ring
$\Pi(n)$ (`ring n`) has the system processes $1, \dots, n$ and the variables $a_i = (a, i)$ for
$a \in E \sqcup O$ and $i < n$: every environment output is indexed with all values, process
$i$ has the outputs $O_i = \{o_i \mid o \in O\}$ and the inputs
$I_i = \{\mathit{send}_{i-1}\} \cup \{e_i \mid e \in \mathit{envIn}\}$, so all processes have
isomorphic input and output sets, indexed by $i$.

A process reads only its own scheduling variable, not that of its successor, so in a
token-passing step the holder takes the same transition as in a step that schedules it alone
with the same other environment outputs: it cannot tell that it passed the token.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
structure ParamTokenRing (E O : Type u) where
  /-- The name $s$ of the scheduling variables. -/
  sched : E
  /-- The names of the environment outputs read by each process. -/
  envIn : Set E
  /-- Each process reads its scheduling variable. -/
  sched_mem_envIn : sched ∈ envIn
  /-- The name $\mathit{send}$ of the token outputs. -/
  send : O

namespace ParamTokenRing

/-- **The scheduling input of the template.** The input $s$ of the template input set
$\{\mathit{rcv}\} \sqcup \mathit{envIn}$ (`Option envIn`, where `none` is the token-passing input
$\mathit{rcv}$).

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def schedIn {E O : Type u} (P : ParamTokenRing E O) : Option P.envIn :=
  some ⟨P.sched, P.sched_mem_envIn⟩

/-- **Inputs of a process of $\Pi(n)$.** The copy at process $i$ of the template input set
`Option envIn`: the token-passing input `none` becomes $\mathit{send}_{i-1}$ and the input
$e \in \mathit{envIn}$ becomes $e_i$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def inCopy {E O : Type u} (P : ParamTokenRing E O) (n : ℕ) (i : Fin n) :
    Option P.envIn → (E ⊕ O) × Fin n
  | none => (.inr P.send, (finRotate n).symm i)
  | some a => (.inl a.val, i)

/-- **Outputs of a process of $\Pi(n)$.** The copy at process $i$ of the template output set
$O$: the output $o$ becomes $o_i$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def outCopy {E O : Type u} (n : ℕ) (i : Fin n) (o : O) : (E ⊕ O) × Fin n :=
  (.inr o, i)

/-- **Output sets of $\Pi(n)$.** The environment outputs $\{e_j \mid e \in E,\ j < n\}$ and,
for the system process $i$, the outputs $O_i = \{o_i \mid o \in O\}$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def outputSets (E O : Type u) (n : ℕ) : Option (Fin n) → Set ((E ⊕ O) × Fin n)
  | none => {v | ∃ a : E, v.1 = .inl a}
  | some i => Set.range (outCopy (E := E) n i)

/-- **The ring $\Pi(n)$.** The token ring with the system processes $1, \dots, n$ (indices
$i < n$), the variables $(E \sqcup O) \times \{0, \dots, n - 1\}$, the inputs
$I_i = \{\mathit{send}_{i-1}\} \cup \{e_i \mid e \in \mathit{envIn}\}$, the environment outputs
$\{e_j \mid e \in E,\ j < n\}$, the outputs $O_i = \{o_i \mid o \in O\}$ of the process $i$, the
scheduling variables $s_i$ and the token outputs $\mathit{send}_i$.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def ring {E O : Type u} (P : ParamTokenRing E O) (n : ℕ) : TokenRing n ((E ⊕ O) × Fin n) where
  inputs i := Set.range (P.inCopy n i)
  outputs := outputSets E O n
  existsUnique_mem_outputs := by
    rintro ⟨a | o, j⟩
    · refine ⟨none, ⟨a, rfl⟩, ?_⟩
      rintro (_ | i) ⟨o, ho⟩
      · rfl
      · simp [outCopy] at ho
    · refine ⟨some j, ⟨o, rfl⟩, ?_⟩
      rintro (_ | i) hi
      · obtain ⟨a, ha⟩ := hi
        simp at ha
      · obtain ⟨o', ho'⟩ := hi
        simp only [outCopy, Prod.mk.injEq, Sum.inr.injEq] at ho'
        rw [ho'.2]
  sched i := (.inl P.sched, i)
  sched_mem_outputs _ := ⟨P.sched, rfl⟩
  sched_mem_inputs _ := ⟨P.schedIn, rfl⟩
  sched_injective _ _ h := congrArg Prod.snd h
  send i := (.inr P.send, i)
  send_mem_outputs _ := ⟨P.send, rfl⟩
  send_mem_inputs i := ⟨none, by simp only [inCopy, Equiv.symm_apply_apply]⟩
  eq_send_of_mem_inputs := by
    rintro i j - v ⟨o, rfl⟩ ⟨_ | a, ha⟩
    · simp only [inCopy, outCopy, Prod.mk.injEq, Sum.inr.injEq] at ha
      obtain ⟨rfl, hj⟩ := ha
      refine ⟨?_, rfl⟩
      rw [← hj, Equiv.apply_symm_apply]
    · simp [inCopy, outCopy] at ha

/-- **The isomorphic processes of $\Pi(n)$.** The copies at the process $i$ of the template
input set `Option envIn` (`inCopy`) and of the template output set $O$ (`outCopy`).

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def copies {E O : Type u} (P : ParamTokenRing E O) (n : ℕ) :
    IsoCopies (P.ring n).toArchitecture (Option P.envIn) O where
  inCopy := P.inCopy n
  outCopy := outCopy n
  inCopy_injective i a b hab := by
    cases a with
    | none =>
      cases b with
      | none => rfl
      | some b => simp [inCopy] at hab
    | some a =>
      cases b with
      | none => simp [inCopy] at hab
      | some b =>
        simp only [inCopy, Prod.mk.injEq, Sum.inl.injEq, and_true] at hab
        exact congrArg some (Subtype.ext hab)
  outCopy_injective i a b hab := by simpa [outCopy] using hab
  range_inCopy _ := rfl
  range_outCopy _ := rfl

/-- **Satisfaction of a parameterized specification in $\Pi(n)$.** An implementation
$\mathcal{T}$ with the template input set `Option envIn` and the template output set $O$
satisfies a parameterized specification $\Phi$ in $\Pi(n)$ when, with the copy of
$\mathcal{T}$ at every process, the word $t \mapsto o(x_t) \cup e_t$ of every run of the token
ring $\Pi(n)$ (`TokenRing.IsRun`) satisfies $\Phi$ (`ParamSpec.Satisfies`).

All copies start in the initial state of $\mathcal{T}$, so at time $0$ every process raises its
token output if the initial holder does, although only the holder's is delivered
(`TokenRing.deliveredLabel`).

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def SatisfiesAt {E O : Type u} (P : ParamTokenRing E O) (n : ℕ) {S : Type u}
    (M : Implementation S (Option P.envIn) O) (Φ : ParamSpec (E ⊕ O)) : Prop :=
  ∀ (x : ℕ → Fin n → S) (h : ℕ → Fin n) (e : ℕ → Set ((E ⊕ O) × Fin n)),
    (P.ring n).IsRun ((P.copies n).copy M) x h e →
      Φ.Satisfies ((P.ring n).toArchitecture.trace ((P.copies n).copy M) x e)

/-- **Fair token passing in a parameterized token ring.** An implementation $\mathcal{T}$ with
the template input and output sets has fair token passing when, for every $n$, the copies of
$\mathcal{T}$ at the processes of $\Pi(n)$ have fair token passing
(`TokenRing.FairTokenPassing`): in every run in which every process is scheduled infinitely
often, the token is passed infinitely often.

As for `TokenRing.FairTokenPassing`, the source uses this notion in Theorem 3.2 without defining
it, and the definition is chosen here.

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Theorem 3.2 (Emerson and Namjoshi), Corollary 3.3, Section 4.2
(adaption to token rings) and Section 5.1 (token-passing networks). -/
def FairTokenPassing {E O : Type u} (P : ParamTokenRing E O) {S : Type u}
    (M : Implementation S (Option P.envIn) O) : Prop :=
  ∀ n : ℕ, (P.ring n).FairTokenPassing ((P.copies n).copy M)

/-- **Isomorphic realizability in $\Pi(n)$.** An LTL formula $\varphi$ over the variables of
$\Pi(n)$ is isomorphically realizable in $\Pi(n)$ when one implementation $\mathcal{T}$ with the
template input and output sets exists that keeps its state when its scheduling input $s$ is
false (`Implementation.KeepsState`) and such that $(\mathcal{T}, \dots, \mathcal{T})$, the copy
of $\mathcal{T}$ at every process, satisfies $\varphi$ in the token ring $\Pi(n)$
(`TokenRing.Satisfies`).

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def IsomorphicallyRealizableAt {E O : Type u} (P : ParamTokenRing E O) (n : ℕ)
    (φ : Formula ((E ⊕ O) × Fin n)) : Prop :=
  ∃ (S : Type u) (M : Implementation S (Option P.envIn) O),
    M.KeepsState P.schedIn ∧ (P.ring n).Satisfies ((P.copies n).copy M) φ

/-- **Parameterized realizability.** A parameterized specification $\Phi$ is parameterized
realizable in the parameterized token ring $\Pi$ when one implementation $\mathcal{T}$ with the
template input and output sets exists that keeps its state when its scheduling input $s$ is
false (`Implementation.KeepsState`) and satisfies $\Phi$ in $\Pi(n)$ with $\mathcal{T}$ at
every process, for every $n$ (`SatisfiesAt`).

Source: S. Jacobs and R. Bloem, "Parameterized synthesis", *Logical Methods in Computer
Science* 10(1), paper 12, 2014, doi:10.2168/LMCS-10(1:12)2014; numbering of the version
arXiv:1401.3588v2: Section 3.1 (parameterized token rings and specifications, isomorphic and
parameterized synthesis). -/
def ParameterizedRealizable {E O : Type u} (P : ParamTokenRing E O)
    (Φ : ParamSpec (E ⊕ O)) : Prop :=
  ∃ (S : Type u) (M : Implementation S (Option P.envIn) O),
    M.KeepsState P.schedIn ∧ ∀ n : ℕ, P.SatisfiesAt n M Φ

end ParamTokenRing

end Cslib.ReactiveSynthesis
