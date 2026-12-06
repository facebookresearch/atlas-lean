/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.MatrixMortality

@[expose] public section

namespace Cslib.MatrixMortalityWanted

open Cslib.Decidability

/-- **The matrix mortality problem.** At fixed positive dimension `d`, a finite set of
integer matrices is mortal exactly when its generated subsemigroup contains zero: a
nonempty ordered product of generators, with repetition allowed, is zero. The restriction
to exactly `k` distinct matrices also requires cardinality `k`. The empty set is never
mortal, while any set containing zero is mortal. In dimension one, mortality is equivalent
to containing zero and is decidable by a multi-stack machine on lists of integer entries,
with duplicates discarded. Every finite set of `1 × 1` integer matrices has this encoding.
Sources: C. Choffrut and J. Karhumäki, "Some decision problems on integer matrices",
RAIRO – Theoretical Informatics and Applications 39(1):125–131 (2005), §2.1,
doi:10.1051/ita:2005007; T. Neary, "Undecidability in binary tag systems and the Post
correspondence problem for five pairs of words", STACS 2015, LIPIcs 30:649–661, §1,
doi:10.4230/LIPIcs.STACS.2015.649. -/
public theorem_wanted matrix_mortality_problem (d : ℕ) [NeZero d] :
    (∀ E : Finset (Matrix (Fin d) (Fin d) ℤ),
      MatrixMortal E ↔ (0 : Matrix (Fin d) (Fin d) ℤ) ∈
        Subsemigroup.closure (↑E : Set _)) ∧
    (∀ (k : ℕ) (E : Finset (Matrix (Fin d) (Fin d) ℤ)),
      MatrixMortalityAt k E ↔ E.card = k ∧
        (0 : Matrix (Fin d) (Fin d) ℤ) ∈ Subsemigroup.closure (↑E : Set _)) ∧
    ¬MatrixMortal (∅ : Finset (Matrix (Fin d) (Fin d) ℤ)) ∧
    (∀ E : Finset (Matrix (Fin d) (Fin d) ℤ),
      (0 : Matrix (Fin d) (Fin d) ℤ) ∈ E → MatrixMortal E) ∧
    (∀ E : Finset (Matrix (Fin 1) (Fin 1) ℤ),
      MatrixMortal E ↔ (0 : Matrix (Fin 1) (Fin 1) ℤ) ∈ E) ∧
    TM2Decidable (fun xs : List ℤ ↦
      MatrixMortal (d := 1) ((xs.map (fun x ↦ Matrix.of fun _ _ ↦ x)).toFinset))

end Cslib.MatrixMortalityWanted
