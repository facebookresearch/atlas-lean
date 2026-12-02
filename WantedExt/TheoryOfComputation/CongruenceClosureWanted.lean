/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Congruence closure decides conjunctions of ground equalities
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Finite.Defs

@[expose] public section

namespace Cslib.Logic.CongruenceClosureWanted

/-- An uninterpreted-function signature: function symbols with arities. Constants are
nullary function symbols. -/
structure EUFSignature where
  /-- The type of function symbols. -/
  funcs : Type*
  /-- The arity of each function symbol. -/
  arity : funcs → ℕ

/-- Ground terms over an uninterpreted-function signature. -/
inductive GTerm (Sig : EUFSignature) : Type where
  /-- Function application to an arity-indexed tuple of argument terms. -/
  | app (f : Sig.funcs) (ts : Fin (Sig.arity f) → GTerm Sig) : GTerm Sig

/-- The subterm relation on ground terms: reflexive, closed under taking function
arguments, and transitive. -/
inductive IsSubterm (Sig : EUFSignature) : GTerm Sig → GTerm Sig → Prop where
  /-- Every term is a subterm of itself. -/
  | refl (t : GTerm Sig) : IsSubterm Sig t t
  /-- Each argument of a function application is a subterm of it. -/
  | arg (f : Sig.funcs) (ts : Fin (Sig.arity f) → GTerm Sig) (i : Fin (Sig.arity f)) :
      IsSubterm Sig (ts i) (GTerm.app f ts)
  /-- Subterms of subterms are subterms. -/
  | trans {a b c : GTerm Sig} : IsSubterm Sig a b → IsSubterm Sig b c → IsSubterm Sig a c

/-- The set of subterms of the equations `E` and disequations `D`: every term `t`
that is a subterm of either side of some pair in `E ∪ D`. -/
def subtermSet (Sig : EUFSignature) (E D : Set (GTerm Sig × GTerm Sig)) : Set (GTerm Sig) :=
  {t | ∃ p ∈ E ∪ D, IsSubterm Sig t p.1 ∨ IsSubterm Sig t p.2}

/-- The congruence closure of a set of ground equations `E` on a term set `S`: the
least relation on `S` containing `E` that is reflexive, symmetric, transitive, and
closed under function application. -/
inductive CongClosureOn (Sig : EUFSignature) (S : Set (GTerm Sig))
    (E : Set (GTerm Sig × GTerm Sig)) : GTerm Sig → GTerm Sig → Prop where
  /-- Equations of `E` whose sides lie in `S` belong to the closure. -/
  | hyp {s t : GTerm Sig} : (s, t) ∈ E → s ∈ S → t ∈ S → CongClosureOn Sig S E s t
  /-- Reflexivity on `S`. -/
  | refl {t : GTerm Sig} : t ∈ S → CongClosureOn Sig S E t t
  /-- Symmetry. -/
  | symm {s t : GTerm Sig} : CongClosureOn Sig S E s t → CongClosureOn Sig S E t s
  /-- Transitivity. -/
  | trans {s u t : GTerm Sig} : CongClosureOn Sig S E s u → CongClosureOn Sig S E u t →
      CongClosureOn Sig S E s t
  /-- Congruence for function application: pointwise related arguments give related
  applications, when both applications lie in `S`. -/
  | congr {f : Sig.funcs} {u v : Fin (Sig.arity f) → GTerm Sig} :
      (∀ i, CongClosureOn Sig S E (u i) (v i)) → GTerm.app f u ∈ S →
      GTerm.app f v ∈ S → CongClosureOn Sig S E (GTerm.app f u) (GTerm.app f v)

/-- An interpretation of an uninterpreted-function signature on a carrier type: a
nonempty carrier with an operation for each function symbol. -/
structure Interp (Sig : EUFSignature) (M : Type*) where
  /-- The carrier is nonempty, as for first-order structures. -/
  nonempty : Nonempty M
  /-- The interpretation of each function symbol. -/
  op : ∀ f : Sig.funcs, (Fin (Sig.arity f) → M) → M

/-- Evaluation of a ground term in an interpretation. -/
def GTerm.eval {Sig : EUFSignature} {M : Type*} (I : Interp Sig M) :
    GTerm Sig → M
  | .app f ts => I.op f (fun i => GTerm.eval I (ts i))

/-- Satisfiability of ground equations `E` with ground disequations `D`: some
interpretation of the function symbols makes every equation true and every
disequation false. -/
def Satisfiable (Sig : EUFSignature) (E D : Set (GTerm Sig × GTerm Sig)) : Prop :=
  ∃ (M : Type*) (I : Interp Sig M),
    (∀ p ∈ E, GTerm.eval I p.1 = GTerm.eval I p.2) ∧
    (∀ p ∈ D, GTerm.eval I p.1 ≠ GTerm.eval I p.2)

/-- Congruence closure decides conjunctions of ground equalities over uninterpreted
function symbols. Let `E` be a finite set of equations and `D` a finite set of
disequations between ground terms, and let `∼` be the congruence closure of `E` on
the set of subterms of `E ∪ D`. Then `E ∪ D` is satisfiable (in some structure
interpreting the function symbols arbitrarily) if and only if no disequation
`s ≠ t` in `D` has `s ∼ t`. Interpretations range over arbitrary carriers and
operations; carriers are required to be nonempty, the standard first-order
assumption of the sources. The statement quantifies over arbitrary signatures, so
it does not reuse `MetaMathlibExt.GTerm` and `MetaMathlibExt.CongClosure`, which
fix a single binary function symbol.
Sources: G. Nelson and D. C. Oppen, "Fast decision procedures based on congruence
closure", Journal of the ACM 27(2):356–364, 1980; R. Nieuwenhuis and A. Oliveras,
"Fast congruence closure and extensions", Information and Computation
205(4):557–580, 2007, Section 2 and Theorem 9; M. Fredrikson, "Deciding
uninterpreted functions (and arrays)", lecture notes for 15-414, Carnegie Mellon
University, 2023, Section 4.1; D. Kroening and O. Strichman, Decision Procedures:
An Algorithmic Point of View, 2nd ed., Springer, 2016. -/
public theorem_wanted congruence_closure_decides_ground_equalities {Sig : EUFSignature}
    {E D : Set (GTerm Sig × GTerm Sig)} (hE : E.Finite) (hD : D.Finite) :
    Satisfiable Sig E D ↔
      ∀ s t, (s, t) ∈ D → ¬ CongClosureOn Sig (subtermSet Sig E D) E s t

end Cslib.Logic.CongruenceClosureWanted
