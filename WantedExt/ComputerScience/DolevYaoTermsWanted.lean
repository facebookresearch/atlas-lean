/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Protocols.DolevYao.Deduction

/-!
# Dolev–Yao terms and inference systems

`Msg (Name ⊕ Variable)` distinguishes names from variables and reuses the standard
signature and structural subterms from `Msg.subterms`. Subterm computation can use
classical decidable equality without restricting the name or variable types.
-/

set_option autoImplicit false

@[expose] public section

universe u v w

namespace Cslib.Crypto.Protocols.DolevYao

/-- Terms over names and variables for the standard Dolev–Yao signature. -/
abbrev Term (Name : Type u) (Variable : Type v) := Msg (Name ⊕ Variable)

/-- A finite list of premise terms and a conclusion, both allowing variables. -/
abbrev InferenceRule (Name : Type u) (Variable : Type v) :=
  List (Term Name Variable) × Term Name Variable

/-- Simultaneous substitution for variables, with a fixed interpretation of names.
Use `id` for ground targets and `Sum.inl` for targets containing names and variables. -/
def instantiate {Name : Type u} {Variable : Type v} {A : Type w}
    (onName : Name → A) (σ : Variable → Msg A) : Term Name Variable → Msg A
  | .atom a => Sum.elim (fun n => Msg.atom (onName n)) σ a
  | .pair m n => .pair (instantiate onName σ m) (instantiate onName σ n)
  | .senc m k => .senc (instantiate onName σ m) (instantiate onName σ k)
  | .aenc m k => .aenc (instantiate onName σ m) (instantiate onName σ k)
  | .pk k => .pk (instantiate onName σ k)

/-- Finite proof-tree deduction: every leaf is a knowledge term, and internal nodes
are substitution instances of rules with nonempty premise lists.
For terms with variables, take `A = Name ⊕ X` and `onName = Sum.inl`;
rule variables may then be replaced by terms containing variables from `X`. -/
inductive Derivation {Name : Type u} {Variable : Type v} {A : Type w}
    (onName : Name → A) (I : Set (InferenceRule Name Variable))
    (S : Set (Msg A)) : Msg A → Prop where
  | mem {t : Msg A} : t ∈ S → Derivation onName I S t
  | rule (r : InferenceRule Name Variable) (σ : Variable → Msg A) :
      r ∈ I →
      r.1 ≠ [] →
      (∀ p ∈ r.1, Derivation onName I S (instantiate onName σ p)) →
      Derivation onName I S (instantiate onName σ r.2)

/-- The intruder deduction question for a finite knowledge set and a target term. -/
def intruderDeductionProblem {Name : Type u} {Variable : Type v} {A : Type w}
    (onName : Name → A) (I : Set (InferenceRule Name Variable))
    (S : Finset (Msg A)) (t : Msg A) : Prop :=
  Derivation onName I (↑S : Set (Msg A)) t

/-- **Dolev–Yao inference system.** The system consists of exactly pairing, symmetric
and asymmetric encryption, both pair projections, and symmetric and asymmetric
decryption. Its substitution-instance proof trees give precisely `Deducible`, also
when target atoms distinguish names and variables. Asymmetric decryption requires
the private key; there is no rule deriving its public key.

Together with `Term`, `Msg.subterms`, `InferenceRule`, `instantiate`, `Derivation`,
and `intruderDeductionProblem`, this records terms, arbitrary rule systems,
proof-tree deduction, and the finite-input intruder deduction problem.

Source: V. Cortier and S. Kremer, *Formal models and techniques for analyzing
security protocols: a tutorial*, Foundations and Trends in Programming Languages
1(3), 2014, doi:10.1561/2500000001, Definitions 3.1, 3.3–3.5 and Figure 3.1. -/
def_wanted dolevYaoInferenceSystem (Name : Type u) :
    let x : Term Name (Fin 2) := .atom (.inr 0)
    let y : Term Name (Fin 2) := .atom (.inr 1)
    { I : Set (InferenceRule Name (Fin 2)) //
      I = {([x, y], Msg.pair x y),
        ([x, y], Msg.senc x y),
        ([x, y], Msg.aenc x y),
        ([Msg.pair x y], x),
        ([Msg.pair x y], y),
        ([Msg.senc x y, y], x),
        ([Msg.aenc x (Msg.pk y), y], x)} ∧
      ∀ (A : Type w) (onName : Name → A) (S : Set (Msg A)) (t : Msg A),
        Derivation onName I S t ↔ Deducible S t }

end Cslib.Crypto.Protocols.DolevYao

end
