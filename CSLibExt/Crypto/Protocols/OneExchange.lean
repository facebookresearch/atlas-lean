/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Negligible
public import Mathlib.Tactic.DeriveFintype

/-!
# Emulation with one exchange of bits

A finite-register special case of the *shape* of Canetti's UC4SS definitions, not an
interpreter for all polynomial-time interactive machines. There are three wired roles: the
environment (0), intermediary (1) and sole main party (2). These labels identify endpoints in
the fixed schedule, not three external identities in the UC4SS sense. There an external identity
is absent from the protocol but has a subroutine in it. Here there is no sender-ID field or
choice of apparent sender. Each directed wire carries one bit. The environment chooses
its input to 2 and command to 1; 1 writes to the backdoor of 2; 2 returns an API output to 0
and a backdoor output to 1; 1 reports to 0, which outputs one bit. The two return handlers
are finite tables chosen during the respective first activations. There is no other schedule,
external ID translation, spawning, corruption or subroutine composition.

Programs below are uniform finite syntax, not one circuit or arbitrary oracle per security
parameter. The parameter is supplied in unary to a public loop controller. A fixed polynomial
in that parameter specifies a loop count or prefix-read length. Count *unrolled* table lookups,
coin draws and scanned cells, not the cost of a Lean evaluation. Copying fixed-width registers,
routing and loop indexing are wiring, not charged gates. This is a polynomial-size schedule
uniformly generated from fixed syntax; it does not identify gate counts with steps on a UC RAM.
An auxiliary string of any finite length is presented read-only to 0; it is not copied in its
entirety at unit cost. Each scan starts at the first cell and pads with an end marker. No gate
has an infinite table or receives the whole string, a clock function, or the parameter as advice.

Source: R. Canetti, *Universally Composable Security: A Tutorial*, UC/EasyUC Summer School,
Boston University, 2025, <https://www.bu.edu/riscs/files/2025/08/Canetti.pdf>, slides 15–24
(static execution, resources and emulation), 25–27 (ideal wrappers), 50–53 (dummy reduction).
The finite language, fixed schedule and gate accounting here are additional restrictions.
-/

@[expose] public section

namespace Cslib.Crypto.OneExchange

open Cslib.Crypto.Framework
open scoped Cslib.Probability.PMF

/-- **Uniform finite-register programs.** A program is a finite expression built from tables,
each a function from one finite set to another; a fresh fair coin; sequential composition; a step
that keeps its input beside its output; and iteration of a body $q(k)$ times, for a fixed
polynomial $q$ with natural coefficients in the unary security parameter $k$. An open program may
also scan the auxiliary bit string a bounded number of cells, and a closed program can be
embedded in an open one. The same program serves at every security parameter.

Source: Derived here. -/
inductive Program : Bool → Type → Type → Type 1 where
  | table {v α β} [Fintype α] [Fintype β] (f : α → β) : Program v α β
  | coin {v} : Program v Unit Bool
  | seq {v α β γ} (first : Program v α β) (next : Program v β γ) : Program v α γ
  | keep {v α β} (body : Program v α β) : Program v α (α × β)
  | loop {v α} (count : Polynomial ℕ) (body : Program v α α) : Program v α α
  | scan {α} [Fintype α] (count : Polynomial ℕ) (step : α → Option Bool → α) : Program true α α
  | embed {α β} (body : Program false α β) : Program true α β

/-- **Polynomial gate clock.** The clock of a program is a polynomial in the security parameter
$k$: a table and a coin cost $1$, sequential composition adds the clocks, keeping the input and
embedding a closed program add nothing, iterating a body $q(k)$ times multiplies its clock by $q$,
and a scan of $q(k)$ cells costs $q$, one per cell read, end markers included.

Source: Derived here. -/
noncomputable def Program.clock {v α β} : Program v α β → Polynomial ℕ
  | @Program.table _ _ _ _ _ _ | .coin => 1
  | .seq f g => f.clock + g.clock
  | .keep f | .embed f => f.clock
  | .loop p f => p * f.clock
  | @Program.scan _ _ p _ => p

/-- **Bounded scan of the auxiliary tape.** Scanning $n$ cells of a bit string $z$ from a state
$a$ updates the state $n$ times, each time with the next bit of $z$, or with an end marker once
$z$ is used up. With $n = 0$ it reads nothing.

Source: Derived here. -/
def scanPrefix {α : Type} (step : α → Option Bool → α) : ℕ → List Bool → α → α
  | 0, _, a => a
  | k + 1, z, a => scanPrefix step k z.tail (step a z.head?)

/-- **Output law of a finite-register program.** At security parameter $k$ and auxiliary bit
string $z$, a program maps each input $a$ to a probability distribution on its outputs: a table
gives its value at $a$; a coin gives a fair bit; a sequential composition runs its second part on
the output of its first, with fresh randomness; keeping the input pairs $a$ with the output;
iterating $q(k)$ times runs the body that often, each time with fresh randomness; a scan of $q(k)$
cells reads the first $q(k)$ cells of $z$; and an embedded closed program runs on the empty
string.

Source: Derived here. -/
noncomputable def Program.eval {v α β} (k : ℕ) (z : List Bool) : Program v α β → α → PMF β
  | @Program.table _ _ _ _ _ f, a => PMF.pure (f a)
  | .coin, _ => fairCoin
  | .seq f g, a => (f.eval k z a).bind (g.eval k z)
  | .keep f, a => (f.eval k z a).map (a, ·)
  | .loop p f, a => (fun μ : PMF _ => μ.bind (f.eval k z))^[p.eval k] (PMF.pure a)
  | @Program.scan _ _ p step, a => PMF.pure (scanPrefix step (p.eval k) z a)
  | .embed f, a => f.eval k [] a
termination_by structural c => c

/-- **Environment inputs and output table.** The first activation of the environment chooses an
input bit for the main party, a command bit for the intermediary, and an output table that maps
the main party's reply bit and the intermediary's report bit to the final bit.

Source: Derived here. -/
structure Plan where
  input : Bool
  command : Bool
  observe : Bool → Bool → Bool
  deriving Fintype

abbrev Environment := Program true Unit Plan
abbrev Intermediary := Program false Bool (Bool × (Bool → Bool))
abbrev Protocol := Program false (Bool × Bool) (Bool × Bool)

/-- **One-exchange execution law.** Take a protocol $\pi$, a closed program from pairs of bits to
pairs of bits; an environment $E$, an open program that chooses its first activation; and an
intermediary $A$, a closed program that maps a bit to a bit and a table on bits. At security
parameter $k$ and auxiliary string $z$: $E$ gives an input bit $x$, a command bit $m$ and an
output table $o$; $A$ maps $m$ to a backdoor bit $u$ and a return table $r$; $\pi$ maps $(x, u)$
to a reply bit $y$ and a backdoor reply bit $v$; and the final bit is $o(y, r(v))$. Only $E$ reads
$z$, the three programs use independent randomness, and no message carries an address or a
sender. The execution law is the probability distribution of the final bit.

Source: Derived here, as the one-exchange case of the protocol execution of R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slides 17 and 20–21. -/
noncomputable def exec (π : Protocol) (E : Environment) (A : Intermediary) (k : ℕ)
    (z : List Bool) : PMF Bool :=
  (E.eval k z ()).bind fun e => (A.eval k [] e.command).bind fun a =>
    (π.eval k [] (e.input, a.1)).map fun r => e.observe r.1 (a.2 r.2)

/-- **Closeness of final-bit ensembles.** Two families $X(k, z)$ and $Y(k, z)$ of probability
distributions on bits, indexed by the security parameter $k$ and the finite bit strings $z$, are
close when the function
$k \mapsto \sup_z |\Pr[X(k, z) = 1] - \Pr[Y(k, z) = 1]|$ is negligible. Only the final bits
are compared.

Source: Derived here, as the bit-output case of the indistinguishability of executions in R.
Canetti, [*Universally Composable Security: A
Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC Summer School, Boston
University (2025), slide 23. -/
def Close (X Y : ℕ → List Bool → PMF Bool) : Prop :=
  NegligibleAdv (fun k => ⨆ z, advantage (X k z) (Y k z))

/-- **Uniform threshold criterion for bit ensembles.** For families $X(k, z)$ and $Y(k, z)$ of
probability distributions on bits, let $a(k, z) = |\Pr[X(k, z) = 1] - \Pr[Y(k, z) = 1]|$. Then
$X$ and $Y$ are close if and only if for each $c \in \mathbb N$ there is a $K \in \mathbb N$
such that $a(k, z) \le 1/k^c$ for every $k \ge K$ and every finite bit string $z$. One $K$ serves
all $z$. Here $1/0$ is read as $0$.

Source: Derived here. -/
theorem close_iff {X Y : ℕ → List Bool → PMF Bool} : Close X Y ↔
    ∀ c : ℕ, ∃ K : ℕ, ∀ k ≥ K, ∀ z, advantage (X k z) (Y k z) ≤ 1 / (k : ℝ) ^ c := by
  rw [Close, negligibleAdv_iff_eventually_le]
  constructor
  · intro h c
    obtain ⟨K, hK⟩ := h c
    refine ⟨K, fun k hk z => (le_ciSup (f := fun w => advantage (X k w) (Y k w)) ?_ z).trans
      (hK k hk)⟩
    exact ⟨1, by rintro _ ⟨w, rfl⟩; exact advantage_le_one _ _⟩
  · intro h c
    obtain ⟨K, hK⟩ := h c
    exact ⟨K, fun k hk => ciSup_le (hK k hk)⟩

/-- **Qualitative one-exchange emulation.** A protocol $\pi$ emulates $\phi$ when for every
intermediary $A$ there is an intermediary $S$ such that for every environment $E$, the execution
laws of $\pi$ with $E$ and $A$ and of $\phi$ with $E$ and $S$ are close. Every program has a
polynomial gate clock, and $S$ is chosen before $E$, the parameter and the auxiliary string.

Source: Derived here, as the one-exchange case of protocol emulation in R. Canetti, [*Universally
Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC
Summer School, Boston University (2025), slides 22–23. -/
def Emulates (π φ : Protocol) : Prop :=
  ∀ A : Intermediary, ∃ S : Intermediary, ∀ E : Environment, Close (exec π E A) (exec φ E S)

/-- **Quantitative one-exchange emulation.** Let $\delta : \mathbb N \to \mathbb N$ and
$\varepsilon : \mathbb N \to \mathbb R$. A protocol $\pi$ emulates $\phi$ with overhead $\delta$
and slack $\varepsilon$ when for every intermediary $A$ and every $t_A : \mathbb N \to \mathbb N$
with $c_A(k) + 1 \le t_A(k)$ for all $k$, where $c_A$ is the gate clock of $A$ and the $1$
counts its return lookup, there is an intermediary $S$ with $c_S(k) + 1 \le \delta(t_A(k))$ for
all $k$, such that for every environment $E$, parameter $k$, bound $t_E \ge c_E(k) + 1$ and
auxiliary string $z$, the total variation distance between the execution laws of $\pi$ with $E$
and $A$ and of $\phi$ with $E$ and $S$ at $k$ and $z$ is less than $\varepsilon(t_E)$. Neither
$\delta$ nor $\varepsilon$ need be monotone.

Source: Derived here, as the one-exchange case of the quantitative formulation in R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slide 24. -/
def EmulatesWithin (δ : ℕ → ℕ) (ε : ℕ → ℝ) (π φ : Protocol) : Prop :=
  ∀ (A : Intermediary) (tA : ℕ → ℕ), (∀ k, A.clock.eval k + 1 ≤ tA k) →
    ∃ S : Intermediary, (∀ k, S.clock.eval k + 1 ≤ δ (tA k)) ∧
      ∀ (E : Environment) (k tE : ℕ), E.clock.eval k + 1 ≤ tE → ∀ z,
        dist (exec π E A k z) (exec φ E S k z) < ε tE

/-- **One-exchange quantitative transitivity.** If $\pi$ emulates $\phi$ with overhead
$\delta_1$ and slack $\varepsilon_1$, and $\phi$ emulates $\psi$ with overhead $\delta_2$ and
slack $\varepsilon_2$, then $\pi$ emulates $\psi$ with overhead $\delta_2 \circ \delta_1$ and
slack $\varepsilon_1 + \varepsilon_2$.

Source: Derived here. -/
theorem EmulatesWithin.trans {δ₁ δ₂ : ℕ → ℕ} {ε₁ ε₂ : ℕ → ℝ} {π φ ψ : Protocol}
    (h₁ : EmulatesWithin δ₁ ε₁ π φ) (h₂ : EmulatesWithin δ₂ ε₂ φ ψ) :
    EmulatesWithin (δ₂ ∘ δ₁) (ε₁ + ε₂) π ψ := by
  intro A tA hA
  obtain ⟨S, hS, hπ⟩ := h₁ A tA hA
  obtain ⟨T, hT, hφ⟩ := h₂ S (δ₁ ∘ tA) hS
  exact ⟨T, hT, fun E k tE hE z => (dist_triangle _ (exec φ E S k z) _).trans_lt
    (add_lt_add (hπ E k tE hE z) (hφ E k tE hE z))⟩

/-- **One-exchange ideal protocol.** For a box $B$, a closed program from pairs of bits to pairs
of bits, the ideal protocol $I_B$ passes the input pair to $B$ through an identity table and the
output pair of $B$ back through another: the main party relays the input bit and the reply bit
between the environment and $B$, and the backdoor bits pass directly between the intermediary and
$B$. The two relays cost two table lookups, counted in the protocol.

Source: Derived here, as the one-party case of the ideal protocol of R. Canetti, [*Universally
Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC
Summer School, Boston University (2025), slides 25–26. -/
def idealProtocol (box : Program false (Bool × Bool) (Bool × Bool)) : Protocol :=
  ((Program.table id).seq box).seq (.table id)

/-- **Identity relays preserve the execution law.** For every box $B$, environment $E$,
intermediary $S$, parameter $k$ and auxiliary string $z$, the execution law of the ideal protocol
$I_B$ with $E$ and $S$ equals that of $B$ itself, run as the protocol, with $E$ and $S$.

Source: Derived here. -/
theorem exec_idealProtocol (box : Protocol) (E : Environment) (S : Intermediary) (k : ℕ)
    (z : List Bool) : exec (idealProtocol box) E S k z = exec box E S k z := by
  simp [exec, idealProtocol, Program.eval, PMF.bind_pure]

/-- **One-exchange realization.** A protocol $\pi$ realizes a box $B$ when $\pi$ emulates the
ideal protocol $I_B$ qualitatively. In $I_B$ the main party relays the environment's input bit to
$B$ and the reply bit of $B$ back, while the simulator gives the backdoor input bit of $B$ and
receives its backdoor reply bit directly.

Source: Derived here, as the one-exchange case of realization in R. Canetti, [*Universally
Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC
Summer School, Boston University (2025), slides 26–27. -/
def Realizes (π : Protocol) (box : Program false (Bool × Bool) (Bool × Bool)) : Prop :=
  Emulates π (idealProtocol box)

/-- **Two-way forwarding intermediary.** The dummy intermediary sends the environment's command
bit unchanged to the backdoor and reports the backdoor reply bit unchanged.

Source: Derived here, as the one-party case of the dummy adversary of R. Canetti, [*Universally
Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf), UC/EasyUC
Summer School, Boston University (2025), slide 50. -/
def dummy : Intermediary := .table fun m => (m, id)

-- Put A in the environment. Its return table becomes part of the environment's observation.
private def absorb (E : Environment) (A : Intermediary) : Environment :=
  E.seq <| (Program.keep ((Program.table Plan.command).seq (.embed A))).seq <|
    .table fun (e, a) => ⟨e.input, a.1, fun y v => e.observe y (a.2 v)⟩

-- Put A outside the dummy's simulator. The two return tables compose in reverse order.
private def wrap (A D : Intermediary) : Intermediary :=
  A.seq <| (Program.keep ((Program.table Prod.fst).seq D)).seq <|
    .table fun (a, s) => (s.1, a.2 ∘ s.2)

private theorem exec_absorb (π : Protocol) (E : Environment) (A D : Intermediary)
    (k : ℕ) (z : List Bool) : exec π (absorb E A) D k z = exec π E (wrap A D) k z := by
  simp [exec, absorb, wrap, Program.eval, PMF.bind_bind, PMF.bind_map, Function.comp_def]

private theorem exec_absorb_dummy (π : Protocol) (E : Environment) (A : Intermediary)
    (k : ℕ) (z : List Bool) : exec π (absorb E A) dummy k z = exec π E A k z := by
  simp [exec, absorb, dummy, Program.eval, PMF.bind_bind, PMF.bind_map]

/-- **Dummy sufficiency for one exchange.** A protocol $\pi$ emulates $\phi$ if and only if
there is one intermediary $D$ such that for every environment $E$, the execution laws of $\pi$
with $E$ and the dummy intermediary and of $\phi$ with $E$ and $D$ are close. The intermediary
$D$ is chosen before $E$, the parameter and the auxiliary string.

Source: Derived here, as the one-exchange case of the dummy-adversary claim of R. Canetti,
[*Universally Composable Security: A Tutorial*](https://www.bu.edu/riscs/files/2025/08/Canetti.pdf),
UC/EasyUC Summer School, Boston University (2025), slide 50, proved on slides 51–53. -/
theorem emulates_iff_dummy (π φ : Protocol) : Emulates π φ ↔
    ∃ D : Intermediary, ∀ E : Environment, Close (exec π E dummy) (exec φ E D) := by
  refine ⟨fun h => h dummy, ?_⟩
  rintro ⟨D, hD⟩ A
  refine ⟨wrap A D, fun E => ?_⟩
  have h := hD (absorb E A)
  simpa only [close_iff, exec_absorb_dummy, exec_absorb (D := D)] using h

end Cslib.Crypto.OneExchange
