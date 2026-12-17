/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`thys/Amortized_Complexity/Amortized_Framework0.thy` (Archive of Formal Proofs, entry `Amortized Complexity`, https://isa-afp.org/entries/Amortized_Complexity.html):
Copyright (c) 2014 Tobias Nipkow. All rights reserved.
Licensed under the BSD License.
Authors: Tobias Nipkow
-/

module

public import CSLibExt.Algorithms.Lean.DataStructures.PotentialMethod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# The unary (sequence) amortized framework

A sequence form of the potential method: unary operations act on one
state type, starting from an initial state whose potential is zero.
The rose-tree framework in `Amortized.Framework` also allows
operations of other arities. The telescoping results `unary_aeq`,
`unary_TA`, and `unary_ub` are specializations of the generic
potential-method API in `PotentialMethod`; `unary_aa1` is the
structure's per-operation bound along a run.

References: T. Nipkow, "Amortized Complexity", Archive of Formal
Proofs (2014, BSD),
`thys/Amortized_Complexity/Amortized_Framework0.thy`
(https://isa-afp.org/entries/Amortized_Complexity.html); T. Nipkow
(ed.), *Functional Data Structures and Algorithms: A Proof Assistant
Approach*, ACM Books, 2025, Chapter 19, for a textbook treatment of
operation sequences and the potential method. Names follow the
terminology of the cited formalization where that aids traceability.
-/

@[expose] public section

set_option autoImplicit false

universe u

namespace Cslib.Algorithms.Lean
namespace Amortized

variable {Op State : Type u}

/- ## The unary (sequence) amortized framework (`Amortized_Framework0.thy`) -/

/-- A unary amortized structure with operation type `Op` and state
type `State`, in a common universe. Its data are an initial state
`init`, a transition `nxt : Op → State → State`, an invariant
`inv`, and real-valued actual cost `T`, potential `Phi`, and bound
`U`. Its proof fields say that `init` satisfies the invariant,
every transition preserves it, `Phi` is nonnegative on invariant
states, `Phi init = 0`, and, for every invariant state `s` and
operation `f`, `T f s + Phi (nxt f s) - Phi s ≤ U f s`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`, locale `Amortized`.) -/
structure UnaryAmortized (Op State : Type u) where
  init : State
  nxt : Op → State → State
  inv : State → Prop
  T : Op → State → ℝ
  Phi : State → ℝ
  U : Op → State → ℝ
  inv_init : inv init
  inv_nxt : ∀ {f s}, inv s → inv (nxt f s)
  ppos : ∀ {s}, inv s → 0 ≤ Phi s
  p0 : Phi init = 0
  U_bound : ∀ {f s}, inv s → T f s + Phi (nxt f s) - Phi s ≤ U f s

/-- The run of a unary amortized structure `A` under the operation
sequence `f : ℕ → Op`, defined by `unaryState A f 0 = A.init` and
`unaryState A f (n + 1) = A.nxt (f n) (unaryState A f n)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`.) -/
def unaryState (A : UnaryAmortized Op State) (f : ℕ → Op) : ℕ → State
  | 0 => A.init
  | n + 1 => A.nxt (f n) (unaryState A f n)

/-- The amortized cost of operation `i` in the run of `A` under
`f : ℕ → Op`: `PotentialMethod.amortizedCost A.Phi (unaryState A f)
(fun i => A.T (f i) (unaryState A f i)) i`, that is, the actual cost
plus the potential of state `i + 1` minus the potential of state `i`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`.) -/
def unaryA (A : UnaryAmortized Op State) (f : ℕ → Op) (i : ℕ) : ℝ :=
  PotentialMethod.amortizedCost A.Phi (unaryState A f)
    (fun i => A.T (f i) (unaryState A f i)) i

/-- For every unary amortized structure `A`, operation sequence
`f : ℕ → Op`, and natural number `n`,
`A.inv (unaryState A f n)`. (T. Nipkow, "Amortized Complexity",
AFP 2014, `Amortized_Framework0.thy`, `inv_state`.) -/
theorem unary_inv_state (A : UnaryAmortized Op State) (f : ℕ → Op) (n : ℕ) :
    A.inv (unaryState A f n) := by
  induction n with
  | zero => exact A.inv_init
  | succ n ih => exact A.inv_nxt ih

/-- For every unary amortized structure `A`, operation sequence
`f : ℕ → Op`, and natural number `n`,
`∑ i ∈ Finset.range n, A.T (f i) (unaryState A f i) =
(∑ i ∈ Finset.range n, unaryA A f i) - A.Phi (unaryState A f n)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`, `aeq`.) -/
theorem unary_aeq (A : UnaryAmortized Op State) (f : ℕ → Op) (n : ℕ) :
    (∑ i ∈ Finset.range n, A.T (f i) (unaryState A f i)) =
      (∑ i ∈ Finset.range n, unaryA A f i) - A.Phi (unaryState A f n) := by
  have h := PotentialMethod.sum_cost_eq A.Phi (unaryState A f)
    (fun i => A.T (f i) (unaryState A f i)) n
  have h0 : A.Phi (unaryState A f 0) = 0 := A.p0
  rw [h0, add_zero] at h
  calc (∑ i ∈ Finset.range n, A.T (f i) (unaryState A f i))
      = (∑ i ∈ Finset.range n, PotentialMethod.amortizedCost A.Phi (unaryState A f)
          (fun i => A.T (f i) (unaryState A f i)) i) - A.Phi (unaryState A f n) := h
    _ = (∑ i ∈ Finset.range n, unaryA A f i) - A.Phi (unaryState A f n) := by
        have hsum : (∑ i ∈ Finset.range n, PotentialMethod.amortizedCost A.Phi (unaryState A f)
            (fun i => A.T (f i) (unaryState A f i)) i) =
          (∑ i ∈ Finset.range n, unaryA A f i) :=
        Finset.sum_congr rfl (fun i _ => rfl)
        rw [hsum]

/-- For every unary amortized structure `A`, operation sequence
`f : ℕ → Op`, and natural number `n`,
`∑ i ∈ Finset.range n, A.T (f i) (unaryState A f i) ≤
∑ i ∈ Finset.range n, unaryA A f i`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`, `TA`.) -/
theorem unary_TA (A : UnaryAmortized Op State) (f : ℕ → Op) (n : ℕ) :
    (∑ i ∈ Finset.range n, A.T (f i) (unaryState A f i)) ≤
      (∑ i ∈ Finset.range n, unaryA A f i) := by
  have h := PotentialMethod.sum_cost_le_sum_amortizedCost_of_nonneg A.Phi
    (unaryState A f) (fun i => A.T (f i) (unaryState A f i))
    A.p0 (fun i => A.ppos (unary_inv_state A f i)) n
  have hsum : (∑ i ∈ Finset.range n,
      PotentialMethod.amortizedCost A.Phi (unaryState A f)
        (fun i => A.T (f i) (unaryState A f i)) i) =
      (∑ i ∈ Finset.range n, unaryA A f i) :=
    Finset.sum_congr rfl (fun i _ => rfl)
  rw [hsum] at h
  exact h

/-- For every unary amortized structure `A`, operation sequence
`f : ℕ → Op`, and index `i`,
`unaryA A f i ≤ A.U (f i) (unaryState A f i)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`, `aa1`.) -/
theorem unary_aa1 (A : UnaryAmortized Op State) (f : ℕ → Op) (i : ℕ) :
    unaryA A f i ≤ A.U (f i) (unaryState A f i) :=
  A.U_bound (unary_inv_state A f i)

/-- For every unary amortized structure `A`, operation sequence
`f : ℕ → Op`, and natural number `n`,
`∑ i ∈ Finset.range n, A.T (f i) (unaryState A f i) ≤
∑ i ∈ Finset.range n, A.U (f i) (unaryState A f i)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Framework0.thy`, `ub`.) -/
theorem unary_ub (A : UnaryAmortized Op State) (f : ℕ → Op) (n : ℕ) :
    (∑ i ∈ Finset.range n, A.T (f i) (unaryState A f i)) ≤
      (∑ i ∈ Finset.range n, A.U (f i) (unaryState A f i)) := by
  have h := PotentialMethod.sum_cost_le_of_amortizedCost_le A.Phi (unaryState A f)
    (fun i => A.T (f i) (unaryState A f i))
    (fun i => A.U (f i) (unaryState A f i)) n
    (fun i _ => unary_aa1 A f i)
  have h0 : A.Phi (unaryState A f 0) = 0 := A.p0
  have hnn : 0 ≤ A.Phi (unaryState A f n) := A.ppos (unary_inv_state A f n)
  rw [h0, add_zero] at h
  exact le_trans h (sub_le_self _ hnn)


end Amortized

end Cslib.Algorithms.Lean
