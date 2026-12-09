/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.Algebra.MvPolynomial.Multilinearize

/-!
# Static Sherali–Adams certificates without twin variables

A summand multiplies one premise by a nonnegative scalar and a product of positive and negative
literals. The occurrences of literals are multisets: repeated factors count toward degree, and
opposite factors on the same variable are not canceled as formal polynomials. The identity holds
in the polynomial ring, whereas the soundness theorem evaluates only on the Boolean cube.

See A. Atserias and J. Ochremiak, *Proof complexity meets algebra*, ACM Trans. Comput. Log.
20(1) (2019), doi:10.1145/3265985; numbering of arXiv:1711.07320v2, §2.3, identities (6) and
(8). We use the inequality presentation, allowing both signs of Boolean equations, and absorb
variable bounds into literal products multiplying the premise `1`.

The hierarchy is due to H. D. Sherali and W. P. Adams, *A hierarchy of relaxations between the
continuous and convex hull representations for zero-one programming problems*, SIAM J. Discrete
Math. 3(3) (1990) 411–430.
-/

@[expose] public section

namespace Cslib.Logic.SheraliAdams

open MvPolynomial

variable {σ : Type*}

/-- A term of a static certificate. `positive` contributes a factor `X i` per occurrence;
`negative` contributes `1 - X i`. The scalar is nonnegative. -/
structure Term (σ : Type*) where
  /-- The premise polynomial, read as `premise ≥ 0`. -/
  premise : MvPolynomial σ ℝ
  /-- The scalar multiplier. -/
  coefficient : ℝ
  /-- The scalar multiplier is nonnegative. -/
  nonneg : 0 ≤ coefficient
  /-- Positive literals, one factor `X i` per occurrence. -/
  positive : Multiset σ
  /-- Negative literals, one factor `1 - X i` per occurrence. -/
  negative : Multiset σ

/-- For a term with premise `P`, coefficient `c`, and positive and negative literal multisets `S`
and `T`, its polynomial is `P · c · ∏_{i∈S} Xᵢ · ∏_{j∈T} (1 − Xⱼ)`, taking one factor per
occurrence. -/
noncomputable def Term.polynomial (t : Term σ) : MvPolynomial σ ℝ :=
  t.premise * C t.coefficient * (t.positive.map X).prod * (t.negative.map (fun i ↦ 1 - X i)).prod

/-- The degree charged to a term counts the degrees of its premise and every literal factor. -/
noncomputable def Term.degree (t : Term σ) : ℕ :=
  t.premise.totalDegree + t.positive.card + t.negative.card

/-- Allowed premises: an input inequality, the unit, or either sign of a Boolean equation. -/
def Term.Admissible (t : Term σ) (H : Set (MvPolynomial σ ℝ)) : Prop :=
  t.premise ∈ H ∨ t.premise = 1 ∨
    ∃ i : σ, t.premise = booleanAxiom ℝ i ∨ t.premise = -booleanAxiom ℝ i

/-- A certificate for `p ≥ c` is a finite sum of admissible terms equal to `p - C c`. -/
def IsDerivation (H : Set (MvPolynomial σ ℝ)) (ts : List (Term σ))
    (p : MvPolynomial σ ℝ) (c : ℝ) : Prop :=
  (∀ t ∈ ts, t.Admissible H) ∧ (ts.map Term.polynomial).sum = p - C c

/-- A refutation derives the impossible inequality `-1 ≥ 0`. -/
def IsRefutation (H : Set (MvPolynomial σ ℝ)) (ts : List (Term σ)) : Prop :=
  IsDerivation H ts (-1) 0

/-- The maximum degree of a term, with value zero for the empty certificate. -/
noncomputable def degree (ts : List (Term σ)) : ℕ := (ts.map Term.degree).foldr max 0

/-- Number of expanded monomials, counted separately in each term before cancellation. -/
noncomputable def monomialSize (ts : List (Term σ)) : ℕ :=
  (ts.map fun t ↦ t.polynomial.support.card).sum

private theorem eval_prod_nonneg (ρ : σ → Bool) (s : Multiset σ) (f : σ → MvPolynomial σ ℝ)
    (hf : ∀ i, 0 ≤ eval (fun j ↦ bit ℝ (ρ j)) (f i)) :
    0 ≤ eval (fun j ↦ bit ℝ (ρ j)) (s.map f).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons i s ih => simpa using mul_nonneg (hf i) ih

/-- Each admissible term evaluates to a nonnegative number on any Boolean solution of `H`. -/
theorem Term.eval_nonneg {t : Term σ} {H : Set (MvPolynomial σ ℝ)} (ht : t.Admissible H)
    (ρ : σ → Bool) (hρ : ∀ p ∈ H, 0 ≤ eval (fun i ↦ bit ℝ (ρ i)) p) :
    0 ≤ eval (fun i ↦ bit ℝ (ρ i)) t.polynomial := by
  have hp : 0 ≤ eval (fun i ↦ bit ℝ (ρ i)) t.premise := by
    rcases ht with h | h | ⟨i, h | h⟩
    · exact hρ _ h
    · simp [h]
    · simp [h]
    · simp [h]
  simp only [Term.polynomial, map_mul, eval_C]
  refine mul_nonneg (mul_nonneg (mul_nonneg hp t.nonneg) ?_) ?_
  · apply eval_prod_nonneg
    intro i
    cases h : ρ i <;> simp [bit, h]
  · apply eval_prod_nonneg
    intro i
    cases h : ρ i <;> simp [bit, h]

/-- A static identity certifying `p ≥ c` gives that bound at every Boolean solution. -/
theorem IsDerivation.sound {H : Set (MvPolynomial σ ℝ)} {ts : List (Term σ)}
    {p : MvPolynomial σ ℝ} {c : ℝ} (h : IsDerivation H ts p c)
    (ρ : σ → Bool) (hρ : ∀ q ∈ H, 0 ≤ eval (fun i ↦ bit ℝ (ρ i)) q) :
    c ≤ eval (fun i ↦ bit ℝ (ρ i)) p := by
  obtain ⟨hadm, heq⟩ := h
  have hsum : 0 ≤ eval (fun i ↦ bit ℝ (ρ i)) (ts.map Term.polynomial).sum := by
    clear heq
    induction ts with
    | nil => simp
    | cons t ts ih =>
      simpa only [List.map_cons, List.sum_cons, map_add] using add_nonneg
        (Term.eval_nonneg (hadm t (by simp)) ρ hρ) (ih fun s hs ↦ hadm s (by simp [hs]))
  simpa [heq] using hsum

/-- The inequalities in a refuted system cannot have a common Boolean solution. -/
theorem IsRefutation.no_solution {H : Set (MvPolynomial σ ℝ)} {ts : List (Term σ)}
    (h : IsRefutation H ts) : ¬ ∃ ρ : σ → Bool, ∀ p ∈ H, 0 ≤ eval (fun i ↦ bit ℝ (ρ i)) p := by
  rintro ⟨ρ, hρ⟩
  have hh := IsDerivation.sound h ρ hρ
  norm_num at hh

end Cslib.Logic.SheraliAdams
