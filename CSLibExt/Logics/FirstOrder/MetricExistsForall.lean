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

Source: R. M. Solovay, R. D. Arthan and J. Harrison, *Some new results on decidability for
elementary algebra and geometry*, Ann. Pure Appl. Logic 163(12) (2012) 1765–1802,
doi:10.1016/j.apal.2012.04.003; numbering of arXiv:0904.3482v3, §§2 and 4.2.
-/

@[expose] public section

namespace Cslib.Logic.MetricExistsForall

/-- Scalar terms in `s` scalar and `p` point variables: variables `scalar i`, rational constants
`rat q`, `neg a`, `plus a b`, `times a b`, and distances `distance i j` between point
variables. -/
inductive Term (s p : ℕ) where
  | scalar (i : Fin s)
  | rat (q : ℚ)
  | neg (a : Term s p)
  | plus (a b : Term s p)
  | times (a b : Term s p)
  | distance (i j : Fin p)

/-- Quantifier-free matrices in `s` scalar and `p` point variables: falsity `bot`, point
equality `pointEq i j`, scalar equality `scalarEq a b` and strict order `lt a b` of scalar terms,
negation `neg` and conjunction `conj`. -/
inductive QF (s p : ℕ) where
  | bot
  | pointEq (i j : Fin p)
  | scalarEq (a b : Term s p)
  | lt (a b : Term s p)
  | neg (a : QF s p)
  | conj (a b : QF s p)

variable {s p : ℕ} {X : Type*} [MetricSpace X]

/-- The value of a scalar term under the scalar assignment `v` and the point assignment `w`:
`scalar i` is `v i`, `rat q` is `q` as a real number, `neg`, `plus` and `times` are negation,
addition and multiplication in `ℝ`, and `distance i j` is `dist (w i) (w j)`. -/
noncomputable def Term.eval (v : Fin s → ℝ) (w : Fin p → X) : Term s p → ℝ
  | .scalar i => v i
  | .rat q => q
  | .neg a => -a.eval v w
  | .plus a b => a.eval v w + b.eval v w
  | .times a b => a.eval v w * b.eval v w
  | .distance i j => dist (w i) (w j)

/-- Truth of a matrix under the scalar assignment `v` and the point assignment `w`: `bot` is
false, `pointEq i j` is `w i = w j`, `scalarEq a b` and `lt a b` compare the values of `a` and
`b` in `ℝ` by `=` and `<`, and `neg` and `conj` are negation and conjunction. -/
def QF.Realize (v : Fin s → ℝ) (w : Fin p → X) : QF s p → Prop
  | .bot => False
  | .pointEq i j => w i = w j
  | .scalarEq a b => a.eval v w = b.eval v w
  | .lt a b => a.eval v w < b.eval v w
  | .neg a => ¬ a.Realize v w
  | .conj a b => a.Realize v w ∧ b.Realize v w

/-- An existential-universal sentence: `es` existential scalar and `ep` existential point
variables, then `us` universal scalar and `up` universal point variables, with a quantifier-free
`matrix : QF (es + us) (ep + up)` listing each sort's existential variables first. -/
structure Sentence where
  es : ℕ
  ep : ℕ
  us : ℕ
  up : ℕ
  matrix : QF (es + us) (ep + up)

/-- The sentence `φ` holds in `X` when there are scalars `x : Fin φ.es → ℝ` and points
`y : Fin φ.ep → X` such that for all scalars `u : Fin φ.us → ℝ` and points `v : Fin φ.up → X`
the matrix holds: `∃ x y, ∀ u v, φ.matrix.Realize (Fin.append x u) (Fin.append y v)`. The
existential choices must work for *every* universal assignment; they may not depend on it. -/
def Sentence.Holds (φ : Sentence) (X : Type*) [MetricSpace X] : Prop :=
  ∃ (x : Fin φ.es → ℝ) (y : Fin φ.ep → X), ∀ (u : Fin φ.us → ℝ) (v : Fin φ.up → X),
    φ.matrix.Realize (Fin.append x u) (Fin.append y v)

/-- The code of a scalar term is `Nat.pair t c`, with tag `t = 0, …, 5` in constructor order
and `c` equal to `i` for `scalar i`, `Encodable.encode q` for `rat q` (the standard encoding of
reduced rationals, not an encoding of arbitrary real numbers), `a.code` for `neg a`,
`Nat.pair a.code b.code` for `plus a b` and `times a b`, and `Nat.pair i j` for
`distance i j`. -/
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

/-- The code of a matrix is `Nat.pair t c`, with tag `t = 0, …, 5` in constructor order and `c`
equal to `0` for `bot`, `Nat.pair i j` for `pointEq i j`, `Nat.pair a.code b.code` for
`scalarEq a b`, `lt a b` and `conj a b`, and `a.code` for `neg a`. -/
def QF.code : QF s p → ℕ
  | .bot => Nat.pair 0 0
  | .pointEq i j => Nat.pair 1 (Nat.pair i j)
  | .scalarEq a b => Nat.pair 2 (Nat.pair a.code b.code)
  | .lt a b => Nat.pair 3 (Nat.pair a.code b.code)
  | .neg a => Nat.pair 4 a.code
  | .conj a b => Nat.pair 5 (Nat.pair a.code b.code)

/-- Distinct matrices in the same context have distinct codes. -/
theorem QF.code_injective : Function.Injective (QF.code (s := s) (p := p)) := by
  intro a
  induction a <;> intro b <;> cases b <;>
    simp [QF.code, Nat.pair_eq_pair, Term.code_injective.eq_iff, Fin.val_inj] <;> grind

/-- The code of a sentence is
`Nat.pair es (Nat.pair ep (Nat.pair us (Nat.pair up matrix.code)))`: the four block sizes and the
code of the matrix. -/
def Sentence.code (φ : Sentence) : ℕ :=
  Nat.pair φ.es (Nat.pair φ.ep (Nat.pair φ.us (Nat.pair φ.up φ.matrix.code)))

/-- The numbering of closed existential-universal sentences is injective. -/
theorem Sentence.code_injective : Function.Injective Sentence.code := by
  rintro ⟨es, ep, us, up, a⟩ ⟨es', ep', us', up', b⟩ h
  simp only [Sentence.code, Nat.pair_eq_pair] at h
  obtain ⟨rfl, rfl, rfl, rfl, h⟩ := h
  rw [QF.code_injective h]

/-- A nonempty metric space, the point sort: a type `carrier` with `MetricSpace` and `Nonempty`
instances. The scalar sort is always the standard real field. -/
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

/-- The set of codes `φ.code` of the sentences `φ` that hold in every member of the class `K`
of nonempty metric spaces. -/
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
