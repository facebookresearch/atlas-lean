/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.CookReckhow
public import CSLibExt.Logics.Propositional.CNF.Basic
import Mathlib.Data.Nat.Find

/-!
# Automatability of CNF refutation systems

An automating machine receives the encoded formula, not a proof or a length bound. The shortest
proof length is used only to measure its time. In the weak variant the proof system that checks
the output may differ from the one that measures the budget. Both sizes count bits in the given
CNF encoding and the proof words, respectively.

## References

* [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
  (§1, p. 1 and note 1, and p. 3)][atseriasMuller2019automatability]
-/

@[expose] public section

namespace Cslib.Complexity.ProofAutomatability

open Computability (Encoding)
open Cslib.Logic.LegacyPL (CNF CNFSat)
open Turing (TM2ComputableAux TM2OutputsInTime)

/-- The language of CNF refutations consists of exactly the encodings of unsatisfiable CNF
formulas. Words not produced by the encoder are not in this language.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, p. 1, contradictory CNFs as refutation inputs)][atseriasMuller2019automatability]. -/
def unsatisfiableCNFLanguage (e : Encoding CNF Bool) : Set (List Bool) :=
  e.encode '' {F | ¬ CNFSat F}

/-- A binary CNF refutation system is a Cook–Reckhow proof system whose exact output language
consists of the encodings of unsatisfiable CNFs. A proof word is a refutation of a formula
when the verifier maps the word to that formula's encoding.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, p. 1, refutation-system interpretation)][atseriasMuller2019automatability]. -/
abbrev CNFRefutationSystem (e : Encoding CNF Bool) :=
  CookReckhowSystem Bool (unsatisfiableCNFLanguage e)

variable {e : Encoding CNF Bool}

/-- For an unsatisfiable formula `F`, the least length of a binary word that the refutation
system `P` maps to the encoding of `F`. There is no value to specify on satisfiable formulas:
unsatisfiability is a hypothesis. This mathematical minimum is not an input to the search
machine.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, p. 1 and note 1, shortest refutation length)][atseriasMuller2019automatability]. -/
noncomputable def shortestProofLength (P : CNFRefutationSystem e) (F : CNF)
    (hF : ¬ CNFSat F) : ℕ := by
  classical
  exact Nat.find (p := fun n ↦ ∃ w : List Bool, P.prove w = e.encode F ∧ w.length = n) (by
    obtain ⟨w, hw⟩ := P.mem_iff_exists_proof.mp (show e.encode F ∈ unsatisfiableCNFLanguage e
      from ⟨F, hF, rfl⟩)
    exact ⟨w.length, w, hw, rfl⟩)

/-- Every unsatisfiable CNF has a refutation attaining the minimum proof length, and no proof
of that formula in the same system is shorter. In particular an empty proof, when valid,
really has length zero.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, p. 1, shortest refutations)][atseriasMuller2019automatability]; the finite-word minimum
is justified here from the Cook–Reckhow range condition. -/
theorem shortestProofLength_spec (P : CNFRefutationSystem e) (F : CNF) (hF : ¬ CNFSat F) :
    (∃ w : List Bool, P.prove w = e.encode F ∧ w.length = shortestProofLength P F hF) ∧
      ∀ w : List Bool, P.prove w = e.encode F → shortestProofLength P F hF ≤ w.length := by
  classical
  let isLength (n : ℕ) : Prop := ∃ w : List Bool, P.prove w = e.encode F ∧ w.length = n
  have hex : ∃ n, isLength n := by
    obtain ⟨w, hw⟩ := P.mem_iff_exists_proof.mp (show e.encode F ∈ unsatisfiableCNFLanguage e
      from ⟨F, hF, rfl⟩)
    exact ⟨w.length, w, hw, rfl⟩
  rw [show shortestProofLength P F hF = Nat.find hex from rfl]
  exact ⟨Nat.find_spec hex, fun w hw ↦ Nat.find_min' hex ⟨w, hw, rfl⟩⟩

/-- A fixed deterministic machine finds `Q`-refutations within the time budget measured by
`P` if, for every unsatisfiable CNF `F`, running on the encoding of `F` alone halts with a word
that `Q` maps to that same encoding. The number of steps is at most `t (|F| + s_P(F))`, where
`|F|` is the encoded length and `s_P(F)` is the shortest `P`-proof length. No run is required
on satisfiable formulas. The two systems use the same CNF encoding.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, pp. 1 and 3, strong and weak automatability)][atseriasMuller2019automatability]. The
weak case uses the direct output-system formulation. -/
def FindsProofsWithin (P Q : CNFRefutationSystem e) (t : ℕ → ℕ) : Prop :=
  ∃ m : TM2ComputableAux Bool Bool, ∀ (F : CNF) (hF : ¬ CNFSat F),
    ∃ w : List Bool, Q.prove w = e.encode F ∧
      Nonempty (TM2OutputsInTime m.tm ((e.encode F).map m.inputAlphabet.symm)
        (some (w.map m.outputAlphabet.symm)) (t ((e.encode F).length + shortestProofLength P F hF)))

/-- A CNF refutation system is automatable in time `t` if one deterministic machine outputs
refutations in that very system, using `t` of the encoded formula length plus the length of
its shortest proof in the same system. Only unsatisfiable formulas are in the promise.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, p. 1 and note 1, general proof systems)][atseriasMuller2019automatability]. -/
def AutomatableInTime (P : CNFRefutationSystem e) (t : ℕ → ℕ) : Prop :=
  FindsProofsWithin P P t

/-- A CNF refutation system is automatable if it is automatable in time bounded by a single
polynomial in the encoded formula length plus the shortest proof length. The polynomial has
natural coefficients and is independent of the formula.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, p. 1 and note 1, polynomial time)][atseriasMuller2019automatability]. -/
def Automatable (P : CNFRefutationSystem e) : Prop :=
  ∃ p : Polynomial ℕ, AutomatableInTime P p.eval

/-- A CNF refutation system is quasi-polynomially automatable if it is automatable in time
`(n + 2) ^ (c * (Nat.log2 (n + 2) + 1) ^ k)` for some natural constants `c` and `k`, with
`n` the encoded formula length plus the shortest proof length. The offset makes the
bound defined uniformly at zero and one without changing its asymptotic class.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, pp. 1–2, quasi-polynomial time)][atseriasMuller2019automatability]. The displayed discrete
majorant makes the quasi-polynomial convention explicit. -/
def QuasiPolynomiallyAutomatable (P : CNFRefutationSystem e) : Prop :=
  ∃ c k : ℕ, AutomatableInTime P (fun n ↦ (n + 2) ^ (c * (Nat.log2 (n + 2) + 1) ^ k))

/-- A CNF refutation system `P` is weakly automatable if for some single CNF refutation system
`Q` on the same encoding, there is a machine that outputs `Q`-refutations in time polynomial
in the formula length plus its shortest `P`-proof length. The time bound is not measured by
the shortest `Q`-proof, and the output need not be a `P`-proof.

Source: [A. Atserias and M. Müller, *Automating Resolution is NP-Hard*
(§1, p. 3, weak automatability)][atseriasMuller2019automatability], in the direct output-system
formulation. -/
def WeaklyAutomatable (P : CNFRefutationSystem e) : Prop :=
  ∃ (Q : CNFRefutationSystem e) (p : Polynomial ℕ), FindsProofsWithin P Q p.eval

end Cslib.Complexity.ProofAutomatability
