/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Normed.Group.Int
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Rat.Encodable

/-!
# Existential-universal sentences about metric spaces

Points have equality and distance, and scalars form the ordered field of real numbers with
rational constants. Indices in the two sorts are separate. Within each quantifier block we
group variables by sort: existential variables of either sort precede all universal variables.
The matrix is quantifier-free, so no other alternations can be encoded.

Source: Solovay, Arthan and Harrison, *Some new results on decidability for elementary algebra
and geometry*, arXiv:0904.3482v3, §§2 and 4.2.
-/

@[expose] public section

namespace Cslib.Logic.MetricExistsForall

/-- Real terms in `s` scalar and `p` point variables. Point terms are variables; distance
is the operation that connects the two sorts. -/
inductive Term (s p : ℕ) where
  | scalar (i : Fin s)
  | rat (q : ℚ)
  | neg (a : Term s p)
  | plus (a b : Term s p)
  | times (a b : Term s p)
  | distance (i j : Fin p)

/-- A quantifier-free Boolean matrix. Other connectives and order comparisons are definable
from negation, conjunction, scalar equality and strict order. -/
inductive QF (s p : ℕ) where
  | bot
  | pointEq (i j : Fin p)
  | scalarEq (a b : Term s p)
  | lt (a b : Term s p)
  | neg (a : QF s p)
  | conj (a b : QF s p)

variable {s p : ℕ} {X : Type*} [MetricSpace X]

/-- Interpret the rational constants in `ℝ` and the distance in the chosen point space. -/
noncomputable def Term.eval (v : Fin s → ℝ) (w : Fin p → X) : Term s p → ℝ
  | .scalar i => v i
  | .rat q => q
  | .neg a => -a.eval v w
  | .plus a b => a.eval v w + b.eval v w
  | .times a b => a.eval v w * b.eval v w
  | .distance i j => dist (w i) (w j)

/-- Truth of the matrix at the indicated scalar and point assignments. -/
def QF.Realize (v : Fin s → ℝ) (w : Fin p → X) : QF s p → Prop
  | .bot => False
  | .pointEq i j => w i = w j
  | .scalarEq a b => a.eval v w = b.eval v w
  | .lt a b => a.eval v w < b.eval v w
  | .neg a => ¬ a.Realize v w
  | .conj a b => a.Realize v w ∧ b.Realize v w

/-- An existential block followed by a universal block, either possibly empty. The matrix
can use only the variables declared in these blocks. -/
structure Sentence where
  es : ℕ
  ep : ℕ
  us : ℕ
  up : ℕ
  matrix : QF (es + us) (ep + up)

/-- Realization of the prefix. Existential choices must work for *every* subsequent
universal assignment; they may not depend on the latter. -/
def Sentence.Holds (φ : Sentence) (X : Type*) [MetricSpace X] : Prop :=
  ∃ (x : Fin φ.es → ℝ) (y : Fin φ.ep → X), ∀ (u : Fin φ.us → ℝ) (v : Fin φ.up → X),
    φ.matrix.Realize (Fin.append x u) (Fin.append y v)

/-- Fixed tagged pairing code for a scalar term. The rational code uses the standard
encoding of reduced rationals, not an encoding of arbitrary real numbers. -/
def Term.code : Term s p → ℕ
  | .scalar i => Nat.pair 0 i
  | .rat q => Nat.pair 1 (Encodable.encode q)
  | .neg a => Nat.pair 2 a.code
  | .plus a b => Nat.pair 3 (Nat.pair a.code b.code)
  | .times a b => Nat.pair 4 (Nat.pair a.code b.code)
  | .distance i j => Nat.pair 5 (Nat.pair i j)

/-- Distinct well-sorted terms in the same context have distinct codes. -/
theorem Term.code_injective : Function.Injective (Term.code (s := s) (p := p)) := by
  intro a
  induction a <;> intro b <;> cases b <;>
    simp [Term.code, Nat.pair_eq_pair, Encodable.encode_inj, Fin.val_inj] <;> grind

/-- Fixed tagged pairing code for the matrix. -/
def QF.code : QF s p → ℕ
  | .bot => Nat.pair 0 0
  | .pointEq i j => Nat.pair 1 (Nat.pair i j)
  | .scalarEq a b => Nat.pair 2 (Nat.pair a.code b.code)
  | .lt a b => Nat.pair 3 (Nat.pair a.code b.code)
  | .neg a => Nat.pair 4 a.code
  | .conj a b => Nat.pair 5 (Nat.pair a.code b.code)

/-- Matrix codes retain the term syntax as well as every Boolean connective. -/
theorem QF.code_injective : Function.Injective (QF.code (s := s) (p := p)) := by
  intro a
  induction a <;> intro b <;> cases b <;>
    simp [QF.code, Nat.pair_eq_pair, Term.code_injective.eq_iff, Fin.val_inj] <;> grind

/-- Sentence codes include four block sizes; neither sort nor quantifier prefix is erased. -/
def Sentence.code (φ : Sentence) : ℕ :=
  Nat.pair φ.es (Nat.pair φ.ep (Nat.pair φ.us (Nat.pair φ.up φ.matrix.code)))

/-- The numbering of closed existential-universal sentences is injective. -/
theorem Sentence.code_injective : Function.Injective Sentence.code := by
  rintro ⟨es, ep, us, up, a⟩ ⟨es', ep', us', up', b⟩ h
  simp only [Sentence.code, Nat.pair_eq_pair] at h
  obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
  rw [QF.code_injective h]

/-- A nonempty metric point sort. The scalar sort is always the standard real field. -/
structure Space where
  carrier : Type
  [metric : MetricSpace carrier]
  [nonempty : Nonempty carrier]

attribute [instance] Space.metric Space.nonempty

/-- The integers with their ordinary absolute-difference metric. -/
def integerLine : Space where
  carrier := ℤ
  metric := inferInstance
  nonempty := inferInstance

/-- Validity of the coded sentences in every member of a class of nonempty metric spaces. -/
def ValidCodes (K : Set Space) : Set ℕ :=
  Sentence.code '' {φ | ∀ M ∈ K, φ.Holds M.carrier}

/-- A well-formed code is valid exactly when all members of the class satisfy its sentence. -/
theorem code_mem_validCodes {K : Set Space} (φ : Sentence) :
    φ.code ∈ ValidCodes K ↔ ∀ M ∈ K, φ.Holds M.carrier := by
  constructor
  · rintro ⟨ψ, hψ, he⟩
    exact Sentence.code_injective he ▸ hψ
  · intro h
    exact ⟨φ, h, rfl⟩

end Cslib.Logic.MetricExistsForall
