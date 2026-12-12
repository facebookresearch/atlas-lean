/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.Partrec
public import Mathlib.Computability.TuringMachine.Tape
public import Mathlib.Geometry.Manifold.IntegralCurve.Transform
public import Mathlib.Geometry.Manifold.VectorBundle.ContMDiffSection
public import Mathlib.Topology.Bases

/-!
# Turing-complete vector fields

A finite computation with a prescribed output window is reduced to the question whether a
positive trajectory enters an open set. Both the point and the open set are produced uniformly
from the finite data. To interpret computability on a manifold, fix a numbering of a topological
basis: a point name enumerates its basic neighborhoods, and an open name enumerates a union of
basic opens. A silent enumeration stage is permitted. No test for *nonmembership* is assumed.

The machine writes and moves in one step. Its tape is Mathlib's two-sided `Turing.Tape` with
finite nonblank support; `Dir.right` moves the head right, i.e. shifts the tape to the left.
Neither the vector field nor its integral curves have to be computable.

## References

* R. Cardona, E. Miranda and D. Peralta-Salas, *Computability and Beltrami fields in Euclidean
  space*, §2.1, Definition 7, <https://arxiv.org/abs/2111.03559v3>.
* R. Cardona, E. Miranda and D. Peralta-Salas, *Turing universality of the incompressible Euler
  equations and a conjecture of Moore*, §2, Definition 2.1, <https://arxiv.org/abs/2104.04356v1>.
* K. Weihrauch, *Computable Analysis: An Introduction*, Springer, 2000.
-/

@[expose] public section

open Set Turing
open scoped Manifold ContDiff

namespace TuringFlow

/-- A reachability query consists of a finite nonempty state set, a numbered alphabet with blank
zero and at least two letters, a total write-and-move transition table, initial and halting
states, the two finite halves of a blank-padded input tape, and a centered output word.

Sources: Cardona–Miranda–Peralta-Salas, <https://arxiv.org/abs/2111.03559v3>, §2.1. -/
structure WindowQuery where
  /-- The number of states minus one; state numbers start at zero.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  states : ℕ
  /-- The alphabet size minus two; symbol zero is blank.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  letters : ℕ
  /-- The state in which computation begins.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  start : Fin (states + 1)
  /-- The state in which computation stops, including when this is the initial state.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  halt : Fin (states + 1)
  /-- Given the current state and symbol, return the next state, symbol to write, and optional
  head movement. No movement means that only the write and state change occur.

Sources: Cardona–Miranda–Peralta-Salas, §2.1. -/
  transition : Fin (states + 1) → Fin (letters + 2) →
    Fin (states + 1) × Fin (letters + 2) × Option Dir
  /-- Symbols strictly to the left of the input head, nearest first, padded with blanks.

Sources: Cardona–Miranda–Peralta-Salas, §2.1, formula (2). -/
  left : List (Fin (letters + 2))
  /-- Symbols beginning at the input head and going right, padded with blanks.

Sources: Cardona–Miranda–Peralta-Salas, §2.1, formula (2). -/
  right : List (Fin (letters + 2))
  /-- The radius of the requested output window, possibly zero.

Sources: Cardona–Miranda–Peralta-Salas, Definition 7. -/
  radius : ℕ
  /-- The prescribed symbol at each of the positions from `-radius` through `radius`, in order.

Sources: Cardona–Miranda–Peralta-Salas, Definition 7. -/
  word : Fin (2 * radius + 1) → Fin (letters + 2)

/-- One step of a finite window query fixes a halted configuration; otherwise it writes the
specified symbol at the head and then performs the specified movement, if any.

Sources: Cardona–Miranda–Peralta-Salas, §2.1, global transition function. -/
def WindowQuery.step (q : WindowQuery)
    (c : Fin (q.states + 1) × Tape (Fin (q.letters + 2))) :
    Fin (q.states + 1) × Tape (Fin (q.letters + 2)) :=
  if c.1 = q.halt then c else
    let (s, b, d) := q.transition c.1 c.2.head
    let w := c.2.write b
    (s, match d with | none => w | some dir => w.move dir)

/-- At stage `n`, run `n` transitions from the finite input; success means the configuration is
halted and every prescribed symbol, including both endpoints, equals the tape at the relative
index `i - radius`.

Sources: Cardona–Miranda–Peralta-Salas, §2.1 and Definition 7. -/
def WindowQuery.matchesAt (q : WindowQuery) (n : ℕ) : Bool :=
  let c := q.step^[n] (q.start, Tape.mk₂ q.left q.right)
  decide (c.1 = q.halt ∧ ∀ i, c.2.nth ((i.val : ℤ) - q.radius) = q.word i)

/-- A finite query is encoded by its sizes, state numbers, row-major instruction table
(`0` = stay, `1` = head left, `2` = head right), input lists, radius and output letters.

Sources: finite serialization of the data in Cardona–Miranda–Peralta-Salas, §2.1, derived here. -/
def WindowQuery.code (q : WindowQuery) : ℕ :=
  let table := List.ofFn fun s => List.ofFn fun a =>
    let (s', b, d) := q.transition s a
    let direction : ℕ := match d with | none => 0 | some .left => 1 | some .right => 2
    (s'.val, b.val, direction)
  Encodable.encode (q.states, q.letters, q.start.val, q.halt.val, table,
    q.left.map Fin.val, q.right.map Fin.val, q.radius, List.ofFn fun i => (q.word i).val)

/-- If a finite query matches at stage `n`, it matches at every later stage `n + m`, since
reaching the halting state freezes the tape as well as the control state.

Sources: derived here from the absorbing transition of §2.1. -/
theorem WindowQuery.matchesAt_add (q : WindowQuery) {n : ℕ} (hn : q.matchesAt n = true) (m : ℕ) :
    q.matchesAt (n + m) = true := by
  let c := q.step^[n] (q.start, Tape.mk₂ q.left q.right)
  change decide (c.1 = q.halt ∧ _) = true at hn
  have h := of_decide_eq_true hn
  have hc : q.step c = c := by simp [WindowQuery.step, h.1]
  have hfix : q.step^[m] c = c := by
    induction m with
    | zero => rfl
    | succ m ih => rw [Function.iterate_succ_apply', ih, hc]
  have heq : q.step^[n + m] (q.start, Tape.mk₂ q.left q.right) = c := by
    rw [Nat.add_comm n m, Function.iterate_add_apply]
    exact hfix
  simpa only [WindowQuery.matchesAt, heq] using hn

section Geometry

variable {E H M : Type*} [instNorm : NormedAddCommGroup E] [instSpace : NormedSpace ℝ E]
  [instTopH : TopologicalSpace H] {I : ModelWithCorners ℝ E H} [instTopM : TopologicalSpace M]
  [instCharts : ChartedSpace H M]

/-- The positive trajectory of a vector field from `x` hits `U` if a solution through `x` at
zero belongs to `U` at some strictly positive time `t`, and solves the equation throughout
`[0,t]`. Values of the curve outside this segment are unrestricted.

Sources: Cardona–Miranda–Peralta-Salas, Definition 7 and footnote 2. -/
def PositiveHit (X : (x : M) → TangentSpace I x) (x : M) (U : Set M) : Prop :=
  ∃ t > (0 : ℝ), ∃ γ : ℝ → M, γ 0 = x ∧ IsMIntegralCurveOn γ X (Icc 0 t) ∧ γ t ∈ U

private theorem positiveHit_smul_of_pos {X : (x : M) → TangentSpace I x} {x : M} {U : Set M}
    {a : ℝ} (ha : 0 < a) (h : PositiveHit X x U) : PositiveHit (a • X) x U := by
  obtain ⟨t, ht, γ, h0, hγ, hU⟩ := h
  refine ⟨t / a, div_pos ht ha, γ ∘ (· * a), by simpa using h0, (hγ.comp_mul a).mono ?_, ?_⟩
  · intro s hs
    exact ⟨mul_nonneg hs.1 ha.le, (le_div_iff₀ ha).mp hs.2⟩
  · simpa [Function.comp_apply, ha.ne'] using hU

/-- Multiplying a vector field by a positive real constant preserves whether a positive
trajectory from a given point hits a given set. Neither completeness nor openness is required.

Sources: derived here by the time change `t ↦ a * t`. -/
theorem positiveHit_smul_iff {a : ℝ} (ha : 0 < a) (X : (x : M) → TangentSpace I x) (x : M)
    (U : Set M) : PositiveHit (a • X) x U ↔ PositiveHit X x U := by
  refine ⟨fun h => ?_, positiveHit_smul_of_pos ha⟩
  simpa [smul_smul, ha.ne'] using positiveHit_smul_of_pos (inv_pos.mpr ha) h

variable [instManifold : IsManifold I ∞ M]

/-- Relative to a numbered topological basis `B`, a smooth vector field is Turing complete if
two uniform computable enumerators, given any finite machine, input tape and output window,
name a point and an open set whose positive-trajectory hit is equivalent to the machine
halting with that window. The point enumerator lists *all* basic neighborhoods of its point;
the open enumerator lists basic opens whose union is the target. Either name may depend on the
entire query, and `none` marks a silent enumeration stage.

Sources: Cardona–Miranda–Peralta-Salas, Definition 7; Weihrauch, *Computable Analysis*. -/
def IsTuringComplete (B : ℕ → Set M) (X : Cₛ^∞⟮I; E, fun x : M => TangentSpace I x⟯) : Prop :=
  TopologicalSpace.IsTopologicalBasis (range B) ∧
    ∃ point target : ℕ → ℕ → Option ℕ, Computable₂ point ∧ Computable₂ target ∧
      ∀ q : WindowQuery, ∃ x : M, (∀ i, x ∈ B i ↔ ∃ n, point q.code n = some i) ∧
        ((∃ n, q.matchesAt n = true) ↔
          PositiveHit X x (⋃ i, ⋃ (_ : ∃ n, target q.code n = some i), B i))

/-- For any numbering of basic sets on a smooth manifold, multiplying a smooth vector field by
a positive constant preserves Turing completeness for that same numbering, with the same point
and open-set algorithms.

Sources: derived here by positive time rescaling, using Definition 7. -/
theorem isTuringComplete_smul_iff {a : ℝ} (ha : 0 < a) (B : ℕ → Set M)
    (X : Cₛ^∞⟮I; E, fun x : M => TangentSpace I x⟯) :
    IsTuringComplete B (a • X) ↔ IsTuringComplete B X := by
  simp only [IsTuringComplete, ContMDiffSection.coe_smul, positiveHit_smul_iff ha]

end Geometry

end TuringFlow
