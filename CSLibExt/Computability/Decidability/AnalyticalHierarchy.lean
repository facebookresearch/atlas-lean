/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import CSLibExt.Computability.Decidability.Degrees

@[expose] public section

/-!
# The analytical hierarchy

Prenex oracle formulas have number quantifiers, function quantifiers over `ℕ → ℕ`, and a
matrix evaluated by a single oracle program, uniform in its function and number arguments.
At positive levels only the function quantifiers contribute to the hierarchy level. The
zeroth level is the union of the arithmetical levels. Completeness uses the existing
`OneOneReducible` relation.

Source: Olivier Finkel, *Three applications to rational relations of the high undecidability
of the infinite Post correspondence problem in a regular ω-language*, Definitions 2.2–2.5,
<https://arxiv.org/abs/1107.5886v1>.
-/

namespace Cslib.Decidability

/-- Combine finitely many function arguments into one oracle. A query with unpaired index
`(i, n)` requests the value of the `i`th function at `n`. Indices outside the tuple return zero. -/
def tupleOracle {m : ℕ} (f : Fin m → ℕ → ℕ) (q : ℕ) : Option ℕ :=
  some (if h : q.unpair.1 < m then f ⟨q.unpair.1, h⟩ q.unpair.2 else 0)

@[simp] theorem tupleOracle_pair {m : ℕ} (f : Fin m → ℕ → ℕ) (i : Fin m) (n : ℕ) :
    tupleOracle f (Nat.pair i n) = some (f i n) := by
  simp [tupleOracle, Nat.unpair_pair, i.isLt]

/-- An oracle-computable Boolean matrix in `m` function and `k` number arguments. One code
must return `0` or `1` for every tuple of functions and every tuple of numbers. -/
structure OracleMatrix (m k : ℕ) where
  code : OracleCode
  total : ∀ (f : Fin m → ℕ → ℕ) (a : Fin k → ℕ),
    ∃ b : Bool, b.toNat ∈ oracleEval (tupleOracle f) code (Encodable.encode (List.ofFn a))

/-- Kinds of quantifiers in a reduced (function-only) prefix. -/
inductive FunctionQuantifier where
  | existsQ
  | forallQ
  deriving DecidableEq

/-- A prenex formula with `m` free function arguments, `k` free number arguments, and an
oracle-computable matrix. Each binder adds its new variable at position zero. At a matrix,
the Boolean flag selects which of its two outputs makes the formula true. -/
inductive AnalyticalFormula : ℕ → ℕ → Type where
  | atom {m k : ℕ} (matrix : OracleMatrix m k) (accept : Bool) : AnalyticalFormula m k
  | existsNat {m k : ℕ} : AnalyticalFormula m (k + 1) → AnalyticalFormula m k
  | forallNat {m k : ℕ} : AnalyticalFormula m (k + 1) → AnalyticalFormula m k
  | existsFun {m k : ℕ} : AnalyticalFormula (m + 1) k → AnalyticalFormula m k
  | forallFun {m k : ℕ} : AnalyticalFormula (m + 1) k → AnalyticalFormula m k

namespace AnalyticalFormula

/-- Evaluate the prenex formula on its free function and number arguments. -/
def Realize : {m k : ℕ} → AnalyticalFormula m k → (Fin m → ℕ → ℕ) → (Fin k → ℕ) → Prop
  | _, _, .atom c b, f, a =>
    b.toNat ∈ oracleEval (tupleOracle f) c.code (Encodable.encode (List.ofFn a))
  | _, _, .existsNat φ, f, a => ∃ n, φ.Realize f (Fin.cons n a)
  | _, _, .forallNat φ, f, a => ∀ n, φ.Realize f (Fin.cons n a)
  | _, _, .existsFun φ, f, a => ∃ g, φ.Realize (Fin.cons g f) a
  | _, _, .forallFun φ, f, a => ∀ g, φ.Realize (Fin.cons g f) a

/-- The function quantifiers of the formula in their original order, ignoring all number
quantifiers. -/
def functionPrefix : {m k : ℕ} → AnalyticalFormula m k → List FunctionQuantifier
  | _, _, .atom _ _ => []
  | _, _, .existsNat φ => φ.functionPrefix
  | _, _, .forallNat φ => φ.functionPrefix
  | _, _, .existsFun φ => .existsQ :: φ.functionPrefix
  | _, _, .forallFun φ => .forallQ :: φ.functionPrefix

end AnalyticalFormula

namespace FunctionQuantifier

/-- Count changes between adjacent quantifiers in the reduced prefix. Consecutive
quantifiers of the same kind do not increase the count. -/
def alternations : List FunctionQuantifier → ℕ
  | [] => 0
  | [_] => 0
  | a :: b :: xs => (if a = b then 0 else 1) + alternations (b :: xs)

end FunctionQuantifier

/-- A predicate on the natural numbers belongs to `Σ¹₀` if it is arithmetical and to
`Σ¹ₙ₊₁` if it is given by an oracle formula whose reduced prefix starts existentially
and has exactly `n` alternations. -/
def IsAnalyticalSigma : ℕ → (ℕ → Prop) → Prop
  | 0, P => ∃ n, IsSigma n P
  | n + 1, P => ∃ φ : AnalyticalFormula 0 1,
    φ.functionPrefix.head? = some .existsQ ∧ FunctionQuantifier.alternations φ.functionPrefix = n ∧
      ∀ x, P x ↔ φ.Realize Fin.elim0 (fun _ => x)

/-- A predicate on the natural numbers belongs to `Π¹₀` if it is arithmetical and to
`Π¹ₙ₊₁` if it is given by an oracle formula whose reduced prefix starts universally
and has exactly `n` alternations. -/
def IsAnalyticalPi : ℕ → (ℕ → Prop) → Prop
  | 0, P => ∃ n, IsPi n P
  | n + 1, P => ∃ φ : AnalyticalFormula 0 1,
    φ.functionPrefix.head? = some .forallQ ∧ FunctionQuantifier.alternations φ.functionPrefix = n ∧
      ∀ x, P x ↔ φ.Realize Fin.elim0 (fun _ => x)

/-- The two sides coincide at level zero: either arithmetical prefix can acquire a
vacuous quantifier of the other kind. -/
theorem isAnalyticalSigma_zero_iff_pi (P : ℕ → Prop) :
    IsAnalyticalSigma 0 P ↔ IsAnalyticalPi 0 P := by
  constructor
  · rintro ⟨n, h⟩
    exact ⟨n + 1, sigma_subset_pi_succ h⟩
  · rintro ⟨n, h⟩
    exact ⟨n + 1, pi_subset_sigma_succ h⟩

/-- A `Σ¹ₙ` predicate is complete if every `Σ¹ₙ` predicate has a computable injective
many-one reduction to it. -/
def IsAnalyticalSigmaComplete (n : ℕ) (P : ℕ → Prop) : Prop :=
  IsAnalyticalSigma n P ∧ ∀ Q, IsAnalyticalSigma n Q → OneOneReducible Q P

/-- A `Π¹ₙ` predicate is complete if every `Π¹ₙ` predicate has a computable injective
many-one reduction to it. -/
def IsAnalyticalPiComplete (n : ℕ) (P : ℕ → Prop) : Prop :=
  IsAnalyticalPi n P ∧ ∀ Q, IsAnalyticalPi n Q → OneOneReducible Q P

end Cslib.Decidability

end
