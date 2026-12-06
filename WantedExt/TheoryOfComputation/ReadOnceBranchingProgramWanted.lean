/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Framework.Advantage

@[expose] public section

namespace Cslib.ReadOnceBranchingProgramWanted

/-- A length-`ℓ` read-once branching program whose layers have at most `w` vertices.
Layer `i` is indexed by `Fin (layerSize i)`, allowing arbitrary finite layers up to relabelling. -/
structure ReadOnceBranchingProgram (w ℓ : ℕ) where
  layerSize : Fin (ℓ + 1) → ℕ
  width_le : ∀ i, layerSize i ≤ w
  start : Fin (layerSize 0)
  accepting : Finset (Fin (layerSize (Fin.last ℓ)))
  transition : (i : Fin ℓ) → Fin (layerSize i.castSucc) → Bool →
    Fin (layerSize i.succ)

/-- The vertex reached after reading the first `i` input bits. -/
def ReadOnceBranchingProgram.state {w ℓ : ℕ} (P : ReadOnceBranchingProgram w ℓ)
    (y : Fin ℓ → Bool) : (i : ℕ) → (hi : i ≤ ℓ) →
      Fin (P.layerSize ⟨i, Nat.lt_succ_of_le hi⟩)
  | 0, _ => P.start
  | i + 1, hi => P.transition ⟨i, by omega⟩
      (P.state y i (by omega)) (y ⟨i, by omega⟩)

/-- Acceptance after following the input-labelled edges through all `ℓ` layers. -/
def ReadOnceBranchingProgram.eval {w ℓ : ℕ} (P : ReadOnceBranchingProgram w ℓ)
    (y : Fin ℓ → Bool) : Bool :=
  decide (P.state y ℓ le_rfl ∈ P.accepting)

/-- **Space-bounded pseudorandomness for read-once branching programs.**
The requested data is the predicate classifying generators, together with its defining
specification: `G : {0,1}^d → {0,1}^ℓ` is `(s, ε)`-pseudorandom exactly when every length-`ℓ`
read-once program with layers of size at most `2^s` has acceptance advantage at most `ε`
between `G(U_d)` and `U_ℓ`. Here `Fin n → Bool` represents an `n`-bit string, and `U_n` is
uniform on all such strings, including the unique empty string when `n = 0`.

The program model has layers `V₀, …, Vℓ`, a start vertex in `V₀`, an accepting subset of `Vℓ`,
and one edge for each Boolean label from every nonterminal vertex to the next layer.
Evaluation reads bit `i` only at transition `i`. Indexing each finite layer by its cardinality
does not restrict the layered graph model. Width `2^s` permits its vertices to be encoded
using `s` bits of space.

Sources: N. Nisan, "Pseudorandom Generators for Space-Bounded Computation",
*Combinatorica* 12(4) (1992); O. Goldreich, *Computational Complexity: A Conceptual Perspective*,
Cambridge University Press (2008); S. P. Vadhan, *Pseudorandomness*,
*Foundations and Trends in Theoretical Computer Science* 7(1–3) (2012). -/
public def_wanted spaceBoundedPseudorandomGenerator :
    { isPRG : (s d ℓ : ℕ) → ℝ → ((Fin d → Bool) → (Fin ℓ → Bool)) → Prop //
      ∀ (s d ℓ : ℕ) (ε : ℝ) (G : (Fin d → Bool) → (Fin ℓ → Bool)),
        isPRG s d ℓ ε G ↔
          ∀ P : ReadOnceBranchingProgram (2 ^ s) ℓ,
            Cslib.Crypto.Framework.advantage
              ((Cslib.Probability.PMF.uniformOfFintype (Fin d → Bool)).map
                (fun seed => P.eval (G seed)))
              ((Cslib.Probability.PMF.uniformOfFintype (Fin ℓ → Bool)).map P.eval) ≤ ε }

end Cslib.ReadOnceBranchingProgramWanted
