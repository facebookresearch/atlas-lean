/-
Copyright (c) Meta Platforms, Inc. and affiliates.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Size
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Bitstring encoding of semialgebraic planning instances

This module defines a bitstring encoding of semialgebraic planning instances:
rational polynomial constraints over `n` variables, with `m` polynomials of degree
at most `d` (see LaValle, *Planning Algorithms*, §3.1.2 and §6.5).

The list representation of polynomials and the size framing below are explicit
modeling choices, not a source-mandated byte layout. The denotation of an instance
is a plain set of points; there is no semialgebraic-set predicate or bridge lemma.
-/

@[expose] public section

namespace MetaMathlibExt.SemialgebraicInstance

/-- A monomial in `n` variables: a rational coefficient and one exponent per variable. -/
structure Monomial (n : ℕ) where
  /-- The rational coefficient. -/
  coeff : ℚ
  /-- The exponent of each variable. -/
  exps : Fin n → ℕ
deriving DecidableEq

/-- A polynomial in `n` variables as a list of monomials; the empty list denotes `0`. -/
structure Poly (n : ℕ) where
  /-- The monomials of the polynomial. -/
  monomials : List (Monomial n)
deriving DecidableEq

/-- Evaluate a `Poly` to a multivariate polynomial, summing `monomial` over the list. -/
noncomputable def Poly.eval {n : ℕ} (p : Poly n) : MvPolynomial (Fin n) ℚ :=
  (p.monomials.map fun m =>
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm m.exps) m.coeff).sum

/-- The empty polynomial evaluates to `0`. -/
@[simp] theorem eval_nil {n : ℕ} : Poly.eval (⟨[]⟩ : Poly n) = 0 := rfl

/-- Boolean combinations of polynomial constraints, naming `Instance.polys` by index. -/
inductive Formula where
  | tt : Formula
  | ff : Formula
  | atom : ℕ → Formula
  | and : Formula → Formula → Formula
  | or : Formula → Formula → Formula
  | not : Formula → Formula
deriving DecidableEq, Repr

/-- A semialgebraic planning instance: dimension, polynomials, and formula. -/
structure Instance where
  /-- The number of variables. -/
  n : ℕ
  /-- The constraint polynomials. -/
  polys : List (Poly n)
  /-- The Boolean combination selecting the feasible set. -/
  formula : Formula
deriving DecidableEq

/-- The number `m` of constraint polynomials. -/
def Instance.m (I : Instance) : ℕ := I.polys.length

/-- The atom indices occurring in a formula. -/
def Formula.atoms : Formula → List ℕ
  | .tt | .ff => []
  | .atom i => [i]
  | .and l r | .or l r => l.atoms ++ r.atoms
  | .not f => f.atoms

/-- Every atom index in the formula is a valid index into `polys`. -/
def Instance.WellFormed (I : Instance) : Prop :=
  ∀ i ∈ I.formula.atoms, i < I.m

/-- The maximum total degree `d` over the polynomials (`0` if there are none). -/
noncomputable def Instance.d (I : Instance) : ℕ :=
  (I.polys.map fun p => (Poly.eval p).totalDegree).max?.getD 0

/-- Bit cost of a monomial: framing plus coefficient bits
    (`1 + bits coeff.num.natAbs` and `bits coeff.den`) plus per-variable exponent bits. -/
def Monomial.size {n : ℕ} (m : Monomial n) : ℕ :=
  1 + (1 + Nat.size m.coeff.num.natAbs) + Nat.size m.coeff.den +
    Finset.univ.sum fun v => (1 + Nat.size (m.exps v))

/-- Bit cost of a polynomial: framing plus the sum of its monomial costs. -/
def Poly.size {n : ℕ} (p : Poly n) : ℕ :=
  1 + (p.monomials.map Monomial.size).sum

/-- Bit cost of a formula: every node costs `1`, `atom i` costs an extra `bits i`. -/
def Formula.size : Formula → ℕ
  | .tt | .ff => 1
  | .atom i => 1 + Nat.size i
  | .and l r | .or l r => 1 + l.size + r.size
  | .not f => 1 + f.size

/-- Bit cost of an instance: `1 + bits I.n` plus polynomial and formula costs. -/
def Instance.size (I : Instance) : ℕ :=
  1 + Nat.size I.n + (I.polys.map Poly.size).sum + I.formula.size

/-- The set of points satisfying the formula; `atom i` means `polys[i] ≤ 0`. -/
noncomputable def Instance.denote (I : Instance) : Set (Fin I.n → ℝ) :=
  go I.formula
where
  /-- Auxiliary recursion for `Instance.denote`. -/
  go : Formula → Set (Fin I.n → ℝ)
    | .tt => Set.univ
    | .ff => ∅
    | .atom i =>
      {x | ∃ p, I.polys[i]? = some p ∧
        MvPolynomial.eval₂ (algebraMap ℚ ℝ) x (Poly.eval p) ≤ 0}
    | .and l r => go l ∩ go r
    | .or l r => go l ∪ go r
    | .not f => (go f)ᶜ

/-- The `ff` formula denotes the empty set. -/
@[simp] theorem denote_ff (n : ℕ) (ps : List (Poly n)) :
    (⟨n, ps, Formula.ff⟩ : Instance).denote = ∅ := rfl

/-- The number of polynomials is bounded by the instance size. -/
theorem m_le_size (I : Instance) : I.m ≤ I.size := by
  have h1 : ∀ i ∈ I.polys.map Poly.size, 1 ≤ i := by
    intro i hi
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hi
    unfold Poly.size
    omega
  have h2 := List.length_le_sum_of_one_le _ h1
  rw [List.length_map] at h2
  unfold Instance.m Instance.size
  omega

/-- Coefficient bits are bounded by the instance size. -/
theorem coeff_bits_le_size {I : Instance} {p : Poly I.n} {m : Monomial I.n}
    (hp : p ∈ I.polys) (hm : m ∈ p.monomials) :
    1 + Nat.size m.coeff.num.natAbs ≤ I.size ∧
      Nat.size m.coeff.den ≤ I.size := by
  have hmono : Monomial.size m ≤ I.size := by
    have h1 : Monomial.size m ≤ (p.monomials.map Monomial.size).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hm)
    have h2 : Poly.size p ≤ (I.polys.map Poly.size).sum :=
      List.le_sum_of_mem (List.mem_map_of_mem hp)
    have h3 : (p.monomials.map Monomial.size).sum ≤ Poly.size p := by
      unfold Poly.size
      omega
    unfold Instance.size
    omega
  have hnum : 1 + Nat.size m.coeff.num.natAbs ≤ Monomial.size m := by
    unfold Monomial.size
    omega
  have hden : Nat.size m.coeff.den ≤ Monomial.size m := by
    unfold Monomial.size
    omega
  exact ⟨le_trans hnum hmono, le_trans hden hmono⟩

/-- Size of the empty instance. -/
theorem size_empty_size (n : ℕ) :
    (⟨n, [], Formula.tt⟩ : Instance).size = 1 + Nat.size n + 1 := rfl

/-- Degree of the empty instance. -/
theorem size_empty_d (n : ℕ) : (⟨n, [], Formula.tt⟩ : Instance).d = 0 := rfl

/-- Denotation of the empty instance. -/
theorem size_empty_denote (n : ℕ) :
    (⟨n, [], Formula.tt⟩ : Instance).denote = Set.univ := rfl

end MetaMathlibExt.SemialgebraicInstance
