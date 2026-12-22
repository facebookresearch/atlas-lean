/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
import Mathlib.Tactic

/-! # A shared counter for binary and ternary interpretations -/

@[expose] public section
namespace DualRadix

/-- **Twelve-state alternating-residue machine.**
The two input letters are digits zero and one. On digit $b$, replace the stored residue
$r$ by $b-r$ modulo twelve. Start and accept at zero. The update uses the fact that the two
radices are each minus one modulo their respective divisibility tests.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 1(q), p. 21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. This common-state
construction is supplied here for the exercise's language. -/
def machine : DFA Bool (Fin 12) where
  start := 0
  accept := {0}
  step q b := ⟨(12-q.val+b.toNat)%12,Nat.mod_lt _ (by decide)⟩

private def value (k : Nat) (w : List Bool) := w.foldl (fun s b => k*s+b.toNat) 0
private theorem invariant (w : List Bool) :
    (machine.eval w).val%3 = value 2 w % 3 ∧ (machine.eval w).val%4 = value 3 w % 4 := by
  induction w using List.reverseRecOn with
  | nil => decide
  | append_singleton w b ih =>
    obtain ⟨h,j⟩ := ih
    rw [DFA.eval_append_singleton]
    simp only [value,List.foldl_append,List.foldl_cons,List.foldl_nil] at h j ⊢
    change ((12-(machine.eval w).val+b.toNat)%12)%3 = _ ∧
      ((12-(machine.eval w).val+b.toNat)%12)%4 = _
    have bound := (machine.eval w).isLt
    cases b <;> simp only [Bool.toNat_false,Bool.toNat_true] <;> constructor <;> omega

/-- **Exact simultaneous divisibility criterion.**
Read any word in big-endian order, allowing initial zeros and giving the empty word value
zero. The machine accepts exactly if its base-two value is a multiple of three and its
base-three value a multiple of four. No digit two is permitted in either interpretation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 1(q), p. 21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The exercise asks
for a DFA for this language; this proof relates both values to one residue. -/
theorem criterion (w : List Bool) : w ∈ machine.accepts ↔
    3 ∣ w.foldl (fun n b => 2*n+b.toNat) 0 ∧ 4 ∣ w.foldl (fun n b => 3*n+b.toNat) 0 := by
  obtain ⟨h,j⟩ := invariant w
  change machine.eval w = 0 ↔ _
  rw [Fin.ext_iff,Nat.dvd_iff_mod_eq_zero,Nat.dvd_iff_mod_eq_zero]
  change (machine.eval w).val = 0 ↔ value 2 w % 3 = 0 ∧ value 3 w % 4 = 0
  have bound := (machine.eval w).isLt; omega

-- Repeated copies of `01` reach all twelve residues; for a target residue `q`, appending
-- `12 - q` copies of that pair gives acceptance from `q` and from no other state.
private def hops (k : Nat) := (List.replicate k [false,true]).flatten
private theorem probes :
    (∀ q : Fin 12, machine.eval (hops q.val) = q) ∧
    ∀ p q : Fin 12, machine.evalFrom p (hops (12-q.val)) = 0 ↔ p=q := by decide

/-- **Every residue is reachable and no two have the same right language.**
Every state is reachable from the start, and any two distinct states differ on some
continuation.

Source: J. Erickson, Models of Computation, Spring 2018, updated 28 December 2018, Lecture 3,
Exercise 1(q), p. 21,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. Reachability and
distinguishability of the states are proved here. -/
theorem separates : (∀ q : Fin 12, ∃ w, machine.eval w = q) ∧
    Function.Injective machine.acceptsFrom := by
  refine ⟨fun q => ⟨_,probes.1 q⟩,?_⟩
  intro p q eq
  have h := Set.ext_iff.mp eq (hops (12-q.val))
  exact (probes.2 p q).1 (h.mpr ((probes.2 q q).2 rfl))

end DualRadix
