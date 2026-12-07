/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Parallel.PRAM
public import Mathlib.Data.Nat.Log
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

namespace Cslib.Parallel.PRAM.PrioritySimulation

/-- A shared cell or private register holds an address, a data word, or a blank. -/
abbrev Word (α : Type*) := Option (ℕ ⊕ α)

/-- Shared memory and `r` private word registers for each of the `p` processors. -/
structure Configuration (α : Type*) (p r : ℕ) where
  memory : ℕ → Word α
  registers : Fin p → Fin r → Word α

/-- A local controller: addresses depend only on the round, processor index and its
own registers; the write and register updates may also use its single read result.
One round charges one read, one local transition and at most one write per processor,
as in `PramProg`. Registers have fixed word capacity; there is no global-memory oracle. -/
structure Controller (α : Type*) (p r : ℕ) where
  readAddr : ℕ → Fin p → (Fin r → Word α) → ℕ
  writeAddr : ℕ → Fin p → (Fin r → Word α) → Option ℕ
  writeValue : ℕ → Fin p → (Fin r → Word α) → Word α → Word α
  nextRegisters : ℕ → Fin p → (Fin r → Word α) → Word α → Fin r → Word α

/-- The shared-memory program induced by the current local registers. -/
def Controller.program {α : Type*} {p r : ℕ} (M : Controller α p r)
    (t : ℕ) (q : Configuration α p r) : PramProg (Word α) p where
  readAddr i := M.readAddr t i (q.registers i)
  compute i := M.writeValue t i (q.registers i)
  writeAddr i := M.writeAddr t i (q.registers i)

/-- A round reads the old memory before updating either memory or registers. -/
def Controller.advance {α : Type*} {p r : ℕ} (M : Controller α p r)
    (t : ℕ) (q : Configuration α p r) : Configuration α p r where
  memory := stepCRCW q.memory (M.program t q)
  registers i := M.nextRegisters t i (q.registers i)
    (q.memory ((M.program t q).readAddr i))

/-- Execution counts every controller round, including scratch initialization and routing. -/
def Controller.run {α : Type*} {p r : ℕ} (M : Controller α p r)
    (initial : Configuration α p r) : ℕ → Configuration α p r
  | 0 => initial
  | t + 1 => M.advance t (M.run initial t)

/-- Every read phase and every write phase of the execution is exclusive. -/
def Controller.Exclusive {α : Type*} {p r : ℕ} (M : Controller α p r)
    (initial : Configuration α p r) (steps : ℕ) : Prop :=
  ∀ t, t < steps → EREW (M.program t (M.run initial t))

/-- The sorting input occupies the first `p` cells; other cells and registers are blank. -/
def sortingInput {p r : ℕ} (keys : Fin p → ℕ) : Configuration Unit p r where
  memory a := if h : a < p then some (.inl (keys ⟨a, h⟩)) else none
  registers _ _ := none

/-- An EREW sorter for this fixed `p` sorts all arrays of `p` natural-number keys in
at most `Tsort` rounds. Its `r * p` private registers and `space` scratch cells together
use at most `Ssort` words, in addition to the first `p` input/output cells. Every read
and write stays within these cells. A permutation preserves key multiplicities. -/
def EREWSorts (p Tsort Ssort : ℕ) : Prop :=
  ∃ (r : ℕ) (M : Controller Unit p r) (steps space : ℕ),
    steps ≤ Tsort ∧ r * p + space ≤ Ssort ∧ ∀ keys : Fin p → ℕ,
      M.Exclusive (sortingInput keys) steps ∧
      (∀ t, t < steps →
        let s := M.program t (M.run (sortingInput keys) t)
        (∀ i, s.readAddr i < p + space) ∧
        (∀ i a, s.writeAddr i = some a → a < p + space)) ∧
      ∃ σ : Equiv.Perm (Fin p), Monotone (keys ∘ σ) ∧
        ∀ i : Fin p, (M.run (sortingInput keys) steps).memory i =
          some (.inl (keys (σ i)))

/-- Original address `a` is represented by cell `2*a`; odd cells are blank scratch.
Registers one and two hold the processor's input read and optional write addresses.
All other registers are blank; request collection into shared scratch is charged. -/
def simulationInput {α : Type*} {p r : ℕ} (mem : ℕ → α)
    (s : PramProg α p) : Configuration α p r where
  memory a := if a % 2 = 0 then some (.inr (mem (a / 2))) else none
  registers i j := if j.val = 1 then some (.inl (s.readAddr i))
    else if j.val = 2 then (s.writeAddr i).map (fun a => Sum.inl a) else none

/-- The execution can access only original data cells and the first `space` scratch cells. -/
def Controller.WithinScratch {α : Type*} {p r : ℕ} (M : Controller α p r)
    (initial : Configuration α p r) (steps space : ℕ) : Prop :=
  ∀ t, t < steps →
    let s := M.program t (M.run initial t)
    (∀ i, s.readAddr i % 2 = 0 ∨ s.readAddr i / 2 < space) ∧
    (∀ i a, s.writeAddr i = some a → a % 2 = 0 ∨ a / 2 < space)

/-- Original memory is never used as scratch: each data write is to a CRCW
destination and stores its final priority-resolved value. -/
def Controller.DataWrites {α : Type*} {p r : ℕ} (M : Controller α p r)
    (initial : Configuration α p r) (steps : ℕ) (mem : ℕ → α)
    (original : PramProg α p) : Prop :=
  ∀ t, t < steps →
    let q := M.run initial t
    let s := M.program t q
    ∀ i a, s.writeAddr i = some (2 * a) →
      (∃ j, original.writeAddr j = some a) ∧
      s.compute i (q.memory (s.readAddr i)) = some (.inr (stepCRCW mem original a))

/-- Register zero contains each processor's original-memory read result. -/
def ReadResults {α : Type*} {p r : ℕ} (hr : 0 < r)
    (q : Configuration α p r) (mem : ℕ → α) (s : PramProg α p) : Prop :=
  ∀ i, q.registers i ⟨0, hr⟩ = some (.inr (mem (s.readAddr i)))

/-- **Reduction of priority CRCW simulation to EREW sorting.** For a fixed `p ≥ 2`,
an EREW sorter for `p` keys using at most `Tsort` rounds and `Ssort` workspace words
yields a simulation of one priority CRCW step on the same `p` processors in
`O(Tsort + ⌈log₂ p⌉)` rounds. The simulator uses `O(p)` additional auxiliary words:
its total private registers and shared scratch are bounded by `C * p + Ssort`.
The sorter's workspace includes its private registers and touched scratch cells;
its `p` input/output cells are covered by the simulation's linear overhead. The
sorter workspace is relocated into auxiliary memory and reused between phases.
Thus no bound on the sorter's workspace is inferred from its running time.

The positive constant is uniform in the sorting bounds, processor count, program,
data type and memory. The controller, execution length and read-phase boundary may
depend on the supplied sorting capability. They are chosen before memory and request
addresses, which enter only through `simulationInput`; the original local compute
functions may be compiled into the controller. All read results are available before
any original-memory write and remain available at termination. Final memory follows
`stepCRCW`: the least-index writer wins and unwritten cells are unchanged. A supplied
logarithmic-time sorter gives a logarithmic upper bound on the slowdown.

The unit-cost local-transition convention is that of `PramProg`; data words and
natural-number addresses are atomic. Reads are simulated before writes. Requests
`(address, index)` can be encoded as `p * address + index`. Collection, sorting,
marking run leaders using a copied neighbor array, accessing each distinct address,
exclusive parallel-prefix replication in `O(log p)` rounds, and routing by processor
index occur in the counted execution. Blank auxiliary memory contains no
input-dependent preprocessing, and each read and write phase is exclusive.

Sources: B. Parhami, *Introduction to Parallel Processing: Algorithms and
Architectures* (Plenum Press, 1999), Fall 2008 Part II "Extreme Models" lecture
slides, Chapter 5, Theorem 5.1 and its sorting/prefix justification;
J. JáJá, *An Introduction to Parallel Algorithms* (Addison-Wesley, 1992). -/
theorem_wanted priorityCRCW_simulation_of_erew_sorting :
    ∃ C : ℕ, 0 < C ∧ ∀ (α : Type) (p : ℕ) (hp : 2 ≤ p)
      (Tsort Ssort : ℕ) (hsort : EREWSorts p Tsort Ssort),
      ∀ compute : Fin p → α → α,
        ∃ (r : ℕ) (hr : 3 ≤ r) (M : Controller α p r) (steps space readEnd : ℕ),
          r * p + space ≤ C * p + Ssort ∧
          steps ≤ C * (Tsort + Nat.clog 2 p) ∧
          readEnd ≤ steps ∧
          ∀ s : PramProg α p, s.compute = compute → ∀ mem : ℕ → α,
            let initial := simulationInput mem s
            M.Exclusive initial steps ∧
            M.WithinScratch initial steps space ∧
            M.DataWrites initial steps mem s ∧
            (∀ t, t < readEnd → ∀ i a,
              (M.program t (M.run initial t)).writeAddr i = some a → a % 2 = 1) ∧
            ReadResults (by omega) (M.run initial readEnd) mem s ∧
            ReadResults (by omega) (M.run initial steps) mem s ∧
            ∀ a, (M.run initial steps).memory (2 * a) = some (.inr (stepCRCW mem s a))

end Cslib.Parallel.PRAM.PrioritySimulation
