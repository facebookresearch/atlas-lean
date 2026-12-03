/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Finite relational templates and the homomorphism problem CSP(A)

Source:
Tomás Feder and Moshe Y. Vardi, "The Computational Structure of Monotone Monadic SNP and
Constraint Satisfaction: A Study through Datalog and Group Theory", SIAM Journal on Computing
28(1) (1998); Andrei Bulatov, Peter Jeavons and Andrei Krokhin, "Classifying the Complexity
of Constraints Using Finite Algebras", SIAM Journal on Computing 34(3) (2005).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

@[expose] public section

namespace MetaMathlibExt.Complexity.CSP

/-!
# Finite relational templates and the homomorphism problem CSP(A)

A relational signature is a finite list of arities; a finite structure over it is a finite
nonempty domain together with, for each symbol, the list of tuples satisfying it. A
homomorphism maps the domain of one structure into that of another, sending every tuple of
every relation to a tuple of the corresponding relation. For a fixed finite template `A`,
`CSP(A)` asks, given a finite input structure `X` over the same signature, whether a
homomorphism `X → A` exists.
-/

/-- **Relational signatures.** A relational signature `τ` is a finite list of natural numbers,
the `i`-th entry being the arity `ar(Rᵢ) ≥ 1` of the `i`-th relation symbol. Finiteness of the
set of symbols is the length of the list. -/
abbrev RelSig := List ℕ

/-- **Signature well-formedness.** A signature is well formed when every arity is at least `1`. -/
def SigWellFormed (σ : RelSig) : Prop :=
  ∀ r ∈ σ, 1 ≤ r

/-- **Finite relational structures.** A finite `τ`-structure is a triple `(σ, n, Rs)` where `σ`
is the signature, `n` is the number of elements of the domain (identified with
`{0, …, n - 1}`), and `Rs` lists, for each symbol in order, the tuples of domain elements
satisfying its relation. Each tuple is a list of domain elements, one atomic constraint
`R(x₁, …, xᵣ)`; jointly they are the conjunction of atomic formulas forming the input. -/
abbrev FinRelStruct := RelSig × ℕ × List (List (List ℕ))

/-- **Well-formed finite structures.** A triple `(σ, n, Rs)` is well formed when `σ` is well
formed, the domain is nonempty (`0 < n`), `Rs` has one entry per symbol, and every tuple
listed for symbol `s` has length `σ(s)` with all entries below `n`. In particular an
empty-domain triple is not a `τ`-structure. -/
def StructWellFormed (X : FinRelStruct) : Prop :=
  SigWellFormed X.1 ∧ 0 < X.2.1 ∧ X.2.2.length = X.1.length ∧
    ∀ s, s < X.1.length →
      ∀ t ∈ X.2.2.getD s [], t.length = X.1.getD s 0 ∧ ∀ v ∈ t, v < X.2.1

/-- **Well-formed templates.** A template is a well-formed structure whose domain is nonempty. -/
def TemplateWellFormed (A : FinRelStruct) : Prop :=
  StructWellFormed A ∧ 0 < A.2.1

/-- **Homomorphisms.** A map `f : ℕ → ℕ` is a homomorphism `X → A` when it sends every vertex
of `X` to a vertex of `A`, both structures share the signature, and the image of every tuple
of every relation of `X` is a listed tuple of the corresponding relation of `A`. -/
def IsHom (X A : FinRelStruct) (f : ℕ → ℕ) : Prop :=
  (∀ x, x < X.2.1 → f x < A.2.1) ∧ X.1 = A.1 ∧
    ∀ s, s < X.1.length → ∀ t ∈ X.2.2.getD s [], t.map f ∈ A.2.2.getD s []

/-- **Existence of homomorphisms.** We write `X → A` when some map is a homomorphism `X → A`. -/
def HomExists (X A : FinRelStruct) : Prop :=
  ∃ f : ℕ → ℕ, IsHom X A f

open Classical in
/-- **The constraint satisfaction problem CSP(A).** For a fixed finite template `A`, this is the
decision problem accepting a bitstring `x` exactly when `x` decodes, under the canonical
bitstring encoding, to a well-formed finite structure `X` over the signature of `A` with
nonempty domain and with `X → A`. Bitstrings that do not decode, decode to malformed
structures (including empty-domain triples, which are not `τ`-structures), or use another
signature are rejected. -/
noncomputable def cspDec (A : FinRelStruct) :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode (α := FinRelStruct) x with
  | some X => decide (StructWellFormed X ∧ 0 < X.2.1 ∧ X.1 = A.1 ∧ HomExists X A)
  | none => false

/-- **Graph targets as single-binary-relation templates.** A target with `m` vertices and edge
list `F` is the template over the signature `[2]` whose single binary relation lists every
edge in both orientations, `[u, v]` and `[v, u]`. Fixing the target of the variable-target
GRAPH HOMOMORPHISM decision problem
`MetaMathlibExt.Complexity.NPComplete.GraphHomomorphism.graphHomomorphismDec` to such a
template is graph `H`-colouring; `k`-colouring is the complete graph on `k` vertices read
this way. The binary relation is symmetric, as in `Cslib.Complexity.Karp.edgeGraph`. -/
def graphTemplate (m : ℕ) (F : List (ℕ × ℕ)) : FinRelStruct :=
  ([2], m, [F.flatMap fun e => [[e.1, e.2], [e.2, e.1]]])

/-- **Every finite-template CSP lies in NP.** Let `A` be a well-formed finite relational
template (finite signature with arities at least `1`, finite nonempty domain). Then `CSP(A)`
is in `Cslib.Complexity.NP`: a candidate homomorphism is a polynomial-size certificate,
checkable against the finitely many listed tuples.

Source: Tomás Feder and Moshe Y. Vardi, "The Computational Structure of Monotone Monadic SNP
and Constraint Satisfaction: A Study through Datalog and Group Theory", SIAM Journal on
Computing 28(1) (1998); Andrei Bulatov, Peter Jeavons and Andrei Krokhin, "Classifying the
Complexity of Constraints Using Finite Algebras", SIAM Journal on Computing 34(3) (2005). -/
public theorem_wanted csp_mem_NP (A : FinRelStruct) (hA : TemplateWellFormed A) :
    cspDec A ∈ Cslib.Complexity.NP

end MetaMathlibExt.Complexity.CSP
