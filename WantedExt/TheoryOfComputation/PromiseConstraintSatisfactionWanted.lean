/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.TheoryOfComputation.ConstraintSatisfactionWanted
public import CSLibExt.Complexity.NPComplete.GraphColoringDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.PCSP

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.CSP
open MetaMathlibExt.Complexity.NPComplete.GraphColoring

/-- For templates `A` and `B`, a bitstring `x` lies in the promise of `PCSP(A, B)` when the
`CSP(A)` decision problem accepts it (it encodes a well-formed structure over the signature of
`A` that maps homomorphically to `A`) or the `CSP(B)` decision problem rejects it (undecodable
and malformed bitstrings included, following the convention of `cspDec`). -/
def pcspPromise (A B : FinRelStruct) (x : List Bool) : Prop :=
  cspDec A x = true ∨ cspDec B x = false

/-- A decision problem `D` solves `PCSP(A, B)` when it accepts every bitstring that the
`CSP(A)` decision problem accepts and rejects every bitstring that the `CSP(B)` decision problem
rejects; other bitstrings may get either answer. -/
def pcspDecisionSolves (A B : FinRelStruct) (D : DecisionProblem) : Prop :=
  ∀ x, (cspDec A x = true → D x = true) ∧
    (cspDec B x = false → D x = false)

/-- A finite homomorphism table with default image zero. Isolated domain elements
need no table entry because the templates have nonempty domains. -/
def pcspWitness (X B : FinRelStruct) (w : List (ℕ × ℕ)) : Prop :=
  IsHom X B (fun v => (w.lookup v).getD 0)

/-- A total search procedure must return a homomorphism to `B` on every input
promised to have a homomorphism to `A`; its other outputs are unrestricted. -/
def pcspSearchSolves (A B : FinRelStruct)
    (S : List Bool → List (ℕ × ℕ)) : Prop :=
  ∀ (x : List Bool) (X : FinRelStruct), bitDecode x = some X →
    StructWellFormed X → X.1 = A.1 → HomExists X A →
      pcspWitness X B (S x)

open Classical in
/-- For a target `B`, the validator accepts a pair `(x, w)` exactly when `x` decodes to a
well-formed structure `X` over the signature of `B` and the table `w` witnesses a homomorphism
`X → B` (in the sense of `pcspWitness`); it rejects every other pair. -/
noncomputable def pcspValidate (B : FinRelStruct)
    (p : List Bool × List (ℕ × ℕ)) : Bool :=
  match bitDecode (α := FinRelStruct) p.1 with
  | some X => decide (StructWellFormed X ∧ X.1 = B.1 ∧ pcspWitness X B p.2)
  | none => false

/-- The decision procedure obtained by one search call followed by validation. -/
noncomputable def pcspDecisionFromSearch (B : FinRelStruct)
    (S : List Bool → List (ℕ × ℕ)) : DecisionProblem :=
  fun x => pcspValidate B (x, S x)

/-- The complete graph `K_k` as a relational template. -/
def cliqueTemplate (k : ℕ) : FinRelStruct :=
  graphTemplate k ((List.range k).flatMap fun u =>
    ((List.range k).filter fun v => u < v).map fun v => (u, v))

/-- Translate a graph instance to a relational structure, adding an isolated vertex
so the empty graph also has a nonempty relational domain. -/
def graphPcspInstance (i : GraphColoringInstance) : FinRelStruct :=
  graphTemplate (i.1 + 1) i.2.1

/-- Promise constraint satisfaction for finite templates `A → B`: decision accepts
`X → A` and rejects `X ↛ B`, excluding `X → B` but `X ↛ A`; search produces
an actual `X → B` homomorphism when `X → A` is promised. Validating the output of
a total search procedure reduces decision to search and preserves polynomial time.
On the diagonal, the decision problem is exactly `cspDec A`.

Approximate graph colouring is `PCSP(K_k, K_c)` for `3 ≤ k ≤ c`, with the
decision and search versions obtained through `graphPcspInstance`. The added
isolated vertex preserves colourability and allows empty graphs. We follow the
prerequisite's conventions of nonempty relational domains and positive relation
arities; undecodable, malformed, or wrong-signature inputs are rejected.
Polynomial time uses the existing canonical bitstring encodings. Search procedures
are total, with correctness required only on promised inputs.

Sources: Libor Barto, Jakub Bulín, Andrei Krokhin and Jakub Opršal,
"Algebraic approach to promise constraint satisfaction", Journal of the ACM 68(4)
(2021), arXiv:1811.00970; Joshua Brakensiek and Venkatesan Guruswami,
"Promise Constraint Satisfaction: Algebraic Structure and a Symmetric Boolean
Dichotomy", ECCC TR16-183 (2016), arXiv:1704.01937. -/
public theorem_wanted pcsp_specification :
    (∀ (A B : FinRelStruct) (hA : TemplateWellFormed A)
        (hB : TemplateWellFormed B) (hSig : A.1 = B.1)
        (hAB : HomExists A B),
      (∀ (X : FinRelStruct) (hX : StructWellFormed X) (hXSig : X.1 = A.1),
        (pcspPromise A B (bitEncode X) ↔ HomExists X A ∨ ¬ HomExists X B) ∧
        (¬ pcspPromise A B (bitEncode X) ↔ HomExists X B ∧ ¬ HomExists X A) ∧
        (HomExists X A → ∃ w : List (ℕ × ℕ), pcspWitness X B w) ∧
        (∀ (D : DecisionProblem), pcspDecisionSolves A B D →
          (HomExists X A → D (bitEncode X) = true) ∧
          (¬ HomExists X B → D (bitEncode X) = false))) ∧
      (∀ (S : List Bool → List (ℕ × ℕ)), pcspSearchSolves A B S →
        pcspDecisionSolves A B (pcspDecisionFromSearch B S) ∧
        (IsPolyTime S → IsPolyTime (pcspDecisionFromSearch B S)))) ∧
    (∀ (A : FinRelStruct) (hA : TemplateWellFormed A) (D : DecisionProblem),
      (∀ x, pcspPromise A A x) ∧
      (pcspDecisionSolves A A D ↔ D = cspDec A)) ∧
    (∀ (k c : ℕ) (hk : 3 ≤ k) (hkc : k ≤ c),
      TemplateWellFormed (cliqueTemplate k) ∧
      TemplateWellFormed (cliqueTemplate c) ∧
      HomExists (cliqueTemplate k) (cliqueTemplate c) ∧
      ∀ (i : GraphColoringInstance) (hi : WellFormed i),
        StructWellFormed (graphPcspInstance i) ∧
        (cspDec (cliqueTemplate k) (bitEncode (graphPcspInstance i)) =
          graphColoringDec (bitEncode (i.1, i.2.1, k))) ∧
        (cspDec (cliqueTemplate c) (bitEncode (graphPcspInstance i)) =
          graphColoringDec (bitEncode (i.1, i.2.1, c))) ∧
        (∀ (D : DecisionProblem),
          pcspDecisionSolves (cliqueTemplate k) (cliqueTemplate c) D →
          (graphColoringDec (bitEncode (i.1, i.2.1, k)) = true →
            D (bitEncode (graphPcspInstance i)) = true) ∧
          (graphColoringDec (bitEncode (i.1, i.2.1, c)) = false →
            D (bitEncode (graphPcspInstance i)) = false)) ∧
        (∀ (S : List Bool → List (ℕ × ℕ)),
          pcspSearchSolves (cliqueTemplate k) (cliqueTemplate c) S →
          graphColoringDec (bitEncode (i.1, i.2.1, k)) = true →
          ∃ coloring : (Graph i).Coloring (Fin c),
            ∀ v : Fin i.1, (coloring v).val =
              ((S (bitEncode (graphPcspInstance i))).lookup v.val).getD 0))

end MetaMathlibExt.Complexity.PCSP
