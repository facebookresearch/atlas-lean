/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Framework.Advantage
public import Mathlib.Data.Fintype.Pi

/-!
# Read-once branching programs and space-bounded pseudorandom generators

A length-`ℓ` branching program reads the `ℓ` bits in order, once each. Its width bounds the
number of states at each layer. A generator fools space `s` with error `ε` if every program of
width at most `2 ^ s` has acceptance probabilities differing by at most `ε` between the
pseudorandom and uniform inputs.

## References

* Salil P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science
  7(1–3) (2012), pp. 1–336, Definition 7.1 and Section 8.2.1, pp. 291–292.
-/

@[expose] public section

namespace Cslib.Complexity.Classes

open Cslib.Crypto.Framework (advantage winProb_map_uniform)
open Cslib.Probability.PMF (uniformOfFintype)

/-- **Read-once branching program.** A program of width at most `w` and length `ℓ` has `ℓ + 1`
layers of at most `w` vertices and starts at a vertex in layer zero. From each vertex of a
nonfinal layer there is one edge for each Boolean label into the next layer (the two edges
may have the same endpoint). The final layer has a Boolean acceptance predicate. The edges
are traversed using the input bits once, in order (Vadhan, Section 8.2.1). -/
structure ReadOnceBranchingProgram (w ℓ : ℕ) where
  /-- The number of vertices in each layer. -/
  layerSize : Fin (ℓ + 1) → ℕ
  /-- Every layer obeys the width bound. -/
  width_le : ∀ i, layerSize i ≤ w
  /-- The vertex of layer zero from which evaluation starts. -/
  start : Fin (layerSize 0)
  /-- The edge selected by a bit, from layer `i` to the following layer. -/
  next : ∀ i : Fin ℓ, Fin (layerSize i.castSucc) → Bool → Fin (layerSize i.succ)
  /-- A Boolean test for membership in the set of accepting vertices of the last layer. -/
  accepts : Fin (layerSize (Fin.last ℓ)) → Bool

namespace ReadOnceBranchingProgram

variable {w ℓ : ℕ} (P : ReadOnceBranchingProgram w ℓ)

/-- **Evaluate a read-once branching program.** Start at the initial vertex, take the edge
labelled `y i` at step `i`, then test acceptance at the last vertex. For length zero there
are no transitions and the acceptance test is on the start vertex (Vadhan, Section 8.2.1). -/
def eval (y : Fin ℓ → Bool) : Bool :=
  P.accepts (Fin.induction (motive := fun i => Fin (P.layerSize i))
    P.start (fun i state => P.next i state (y i)) (Fin.last ℓ))

/-- **Evaluation from a trace.** If a sequence of vertices starts at the initial vertex and
follows the input-labelled transition at every step, the program accepts exactly when its
last vertex is accepting. -/
theorem eval_eq_accepts_of_trace (y : Fin ℓ → Bool)
    (v : (i : Fin (ℓ + 1)) → Fin (P.layerSize i)) (h₀ : v 0 = P.start)
    (hs : ∀ i : Fin ℓ, v i.succ = P.next i (v i.castSucc) (y i)) :
    P.eval y = P.accepts (v (Fin.last ℓ)) := by
  let run : (i : Fin (ℓ + 1)) → Fin (P.layerSize i) :=
    Fin.induction P.start (fun i state => P.next i state (y i))
  have h (i : Fin (ℓ + 1)) : run i = v i := by
    induction i using Fin.induction with
    | zero => simpa only [run, Fin.induction_zero] using h₀.symm
    | succ i ih =>
      change P.next i (run i.castSucc) (y i) = v i.succ
      rw [ih, hs i]
  exact congrArg P.accepts (h (Fin.last ℓ))

end ReadOnceBranchingProgram

/-- **Space-bounded pseudorandom generator.** A map `G` from `d` bits to `ℓ` bits is
`(s, ε)`-pseudorandom if every length-`ℓ` read-once branching program of width at most `2 ^ s`
has distinguishing advantage at most `ε` between `G` of a uniform seed and a uniform `ℓ`-bit
word. This is an absolute difference of acceptance probabilities (Vadhan, Section 8.2.1).
The unique empty bit string is used when either length is zero, and no seed stretch or
computational efficiency is required. -/
noncomputable def IsSpaceBoundedPRG {d ℓ : ℕ} (G : (Fin d → Bool) → (Fin ℓ → Bool))
    (s : ℕ) (ε : ℝ) : Prop :=
  ∀ P : ReadOnceBranchingProgram (2 ^ s) ℓ,
    advantage ((uniformOfFintype (Fin d → Bool)).map (P.eval ∘ G))
      ((uniformOfFintype (Fin ℓ → Bool)).map P.eval) ≤ ε

/-- **Counting characterization of space-bounded pseudorandomness.** For each program in the
width bound, the two probabilities are the fraction of seeds whose generated word is accepted
and the fraction of words accepted, respectively. -/
theorem isSpaceBoundedPRG_iff_counts {d ℓ : ℕ} (G : (Fin d → Bool) → (Fin ℓ → Bool))
    (s : ℕ) (ε : ℝ) : IsSpaceBoundedPRG G s ε ↔
      ∀ P : ReadOnceBranchingProgram (2 ^ s) ℓ,
        |((Finset.univ.filter fun z => P.eval (G z) = true).card : ℝ) /
            Fintype.card (Fin d → Bool) -
          ((Finset.univ.filter fun y => P.eval y = true).card : ℝ) /
            Fintype.card (Fin ℓ → Bool)| ≤ ε := by
  simp only [IsSpaceBoundedPRG, advantage, winProb_map_uniform, Function.comp_apply]

end Cslib.Complexity.Classes
