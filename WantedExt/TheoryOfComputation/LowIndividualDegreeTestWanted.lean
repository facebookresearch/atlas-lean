/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic

/-!
# The simultaneous low individual degree test and perfect completeness
-/

@[expose] public section

namespace LowIndividualDegreeTestWanted

def axisDirection {F : Type*} [Field F] {m : ℕ} (i : Fin m) : Fin m → F :=
  fun j => if j = i then 1 else 0

def diagonalDirection {F : Type*} [Field F] {m : ℕ}
    (i : Fin m) (v : Fin m → F) : Fin m → F :=
  fun j => if j < i then 0 else v j

def linePoint {F : Type*} [Field F] {m : ℕ}
    (u v : Fin m → F) (r : F) : Fin m → F :=
  fun j => u j + r * v j

/-- Parameter in the canonical complement of the direction's first nonzero pivot.
For a zero direction, the singleton's parameter is chosen to be zero. -/
noncomputable def lineParameter {F : Type*} [Field F] {m : ℕ}
    (u v : Fin m → F) : F := by
  classical
  let pivots := Finset.univ.filter fun j => v j ≠ 0
  exact if h : pivots.Nonempty then u (pivots.min' h) / v (pivots.min' h) else 0

noncomputable def lineBase {F : Type*} [Field F] {m : ℕ}
    (u v : Fin m → F) : Fin m → F :=
  fun j => u j - lineParameter u v * v j

noncomputable def lineRestriction {F : Type*} [Field F] {m : ℕ}
    (g : MvPolynomial (Fin m) F) (u v : Fin m → F) : Polynomial F :=
  MvPolynomial.eval₂Hom Polynomial.C
    (fun j => Polynomial.C (u j) + Polynomial.C (v j) * Polynomial.X) g

inductive Question (F : Type*) (m : ℕ) where
  | point (u : Fin m → F)
  | axis (u : Fin m → F) (i : Fin m)
  | diagonal (u : Fin m → F) (i : Fin m) (v : Fin m → F)

def Question.kind {F : Type*} {m : ℕ} : Question F m → Fin 3
  | .point _ => 0
  | .axis _ _ => 1
  | .diagonal _ _ _ => 2

def Answer {F : Type*} [Field F] {m : ℕ} (d k : ℕ) : Question F m → Type _
  | .point _ => Fin k → F
  | .axis _ _ => Fin k → {p : Polynomial F // p.natDegree ≤ d}
  | .diagonal _ _ _ => Fin k → {p : Polynomial F // p.natDegree ≤ m * d}

abbrev Seed (F : Type*) (m : ℕ) :=
  (Fin 3 × Fin 3) × (Fin m → F) × Fin m × (Fin m → F)

noncomputable def view {F : Type*} [Field F] {m : ℕ}
    (a : Fin 3) (u : Fin m → F) (i : Fin m) (v : Fin m → F) : Question F m :=
  if a = 0 then .point u
  else if a = 1 then .axis (lineBase u (axisDirection i)) i
  else .diagonal (lineBase u (diagonalDirection i v)) i (diagonalDirection i v)

/-- Probability of an event when every element of a finite seed space is equally likely. -/
noncomputable def uniformProbability (α : Type*) [Fintype α] (event : α → Prop) : ℝ := by
  classical
  exact ((Finset.univ.filter event).card : ℝ) / (Fintype.card α : ℝ)

noncomputable def lineAgreement {F : Type*} [Field F] {m k : ℕ}
    (u v p : Fin m → F) (f : Fin k → Polynomial F) (a : Fin k → F) : Prop :=
  (∃ r : F, p = linePoint u v r) →
    ∀ j : Fin k, (f j).eval (lineParameter (fun i => p i - u i) v) = a j

noncomputable def accepts {F : Type*} [Field F] {m : ℕ} (d k : ℕ) :
    (x y : Question F m) → Answer d k x → Answer d k y → Prop
  | .point _, .point _, a, b => a = b
  | .axis _ _, .axis _ _, a, b => a = b
  | .diagonal _ _ _, .diagonal _ _ _, a, b => a = b
  | .axis u i, .point p, a, b =>
      lineAgreement u (axisDirection i) p (fun j => (a j).val) b
  | .point p, .axis u i, a, b =>
      lineAgreement u (axisDirection i) p (fun j => (b j).val) a
  | .diagonal u i v, .point p, a, b =>
      lineAgreement u (diagonalDirection i v) p (fun j => (a j).val) b
  | .point p, .diagonal u i v, a, b =>
      lineAgreement u (diagonalDirection i v) p (fun j => (b j).val) a
  | .axis _ _, .diagonal _ _ _, _, _ => True
  | .diagonal _ _ _, .axis _ _, _, _ => True

/-- The simultaneous low individual degree test, including perfect completeness.
The uniform seed uses shared point, coordinate, and direction registers for both players.
Lines are encoded using the canonical projection along their direction, with the first
nonzero coordinate as pivot; zero directions are retained. The coordinate register is
the uniform index induced by the source's equal-sized partition of the field register.
Answers are formal univariate polynomials, bounded separately for axis and diagonal lines.
For every fixed tuple of formal multivariate polynomials bounded in each variable,
one question-local response function supplies their values and restrictions to both players
and has winning probability exactly one under the specified sampler and verifier.

Source: Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, "MIP* = RE",
arXiv:2001.04383v4, Section 7.1.1, Definitions 7.1–7.6 and Figure 3;
the canonical complement is defined in Section 3.2, Definitions 3.7–3.11. -/
theorem_wanted simultaneous_low_individual_degree_test_wanted
    (F : Type*) [Field F] [Fintype F] (q t m d k : ℕ)
    (hq : q = 2 ^ t) (ht : Odd t) (hcard : Fintype.card F = q)
    (hm : 1 ≤ m) (hd : 1 ≤ d) (hk : 1 ≤ k) (hdiv : m ∣ q) :
    ∃ (Q : Seed F m → Question F m × Question F m)
      (V : (x y : Question F m) → Answer d k x → Answer d k y → Prop),
      (∀ s : Seed F m,
        Q s = (view s.1.1 s.2.1 s.2.2.1 s.2.2.2,
          view s.1.2 s.2.1 s.2.2.1 s.2.2.2)) ∧
      (∀ a b : Fin 3,
        uniformProbability (Seed F m)
          (fun s => ((Q s).1.kind, (Q s).2.kind) = (a, b)) = (9 : ℝ)⁻¹) ∧
      (∀ (u : Fin m → F) (i : Fin m) (v : Fin m → F),
        uniformProbability (Seed F m) (fun s => s.2 = (u, i, v)) =
          ((m * q ^ (2 * m) : ℕ) : ℝ)⁻¹) ∧
      (∀ (x y : Question F m) (a : Answer d k x) (b : Answer d k y),
        V x y a b ↔ accepts d k x y a b) ∧
      (∀ (g : Fin k → MvPolynomial (Fin m) F)
        (hdegree : ∀ (j : Fin k) (i : Fin m), (g j).degreeOf i ≤ d),
        ∃ S : (x : Question F m) → Answer d k x,
          (∀ u : Fin m → F, S (.point u) = fun j => MvPolynomial.eval u (g j)) ∧
          (∀ (u : Fin m → F) (i : Fin m) (j : Fin k),
            (S (.axis u i) j).val = lineRestriction (g j) u (axisDirection i)) ∧
          (∀ (u : Fin m → F) (i : Fin m) (v : Fin m → F) (j : Fin k),
            (S (.diagonal u i v) j).val =
              lineRestriction (g j) u (diagonalDirection i v)) ∧
          uniformProbability (Seed F m)
            (fun s => V (Q s).1 (Q s).2 (S (Q s).1) (S (Q s).2)) = 1)

end LowIndividualDegreeTestWanted
