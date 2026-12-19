/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.MonomialOrder
public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Macaulay matrices of a polynomial system

For a finite system of polynomials over a field, the affine Macaulay matrix tabulates the
coefficients of all monomial multiples of the system up to a degree bound, with columns indexed
by monomials in decreasing monomial order; the homogeneous variant restricts to exact degree.

References: D. Lazard, "Gröbner bases, Gaussian elimination and resolution of systems of
algebraic equations", EUROCAL 1983, LNCS 162, Springer, 1983, Section 2,
https://doi.org/10.1007/3-540-12868-9_99; M. Bardet, J.-C. Faugère, B. Salvy, "On the
complexity of the F₅ Gröbner basis algorithm", J. Symbolic Comput. 70, 2015, Section 2,
https://doi.org/10.1016/j.jsc.2014.09.025.
-/

set_option autoImplicit false

namespace WantedExt.ComputerScience.MacaulayMatrixWanted

public abbrev AffineCol (n d : ℕ) : Type :=
  { u : Fin n →₀ ℕ // u.sum (fun _ e => e) ≤ d }

public abbrev AffineRow {k : Type*} [CommSemiring k] {n s : ℕ}
    (F : Fin s → MvPolynomial (Fin n) k) (d : ℕ) : Type :=
  { p : (Fin n →₀ ℕ) × Fin s //
    p.1.sum (fun _ e => e) + (F p.2).totalDegree ≤ d }

public abbrev HomogeneousCol (n d : ℕ) : Type :=
  { u : Fin n →₀ ℕ // u.sum (fun _ e => e) = d }

public abbrev HomogeneousRow {k : Type*} [CommSemiring k] {n s : ℕ}
    (F : Fin s → MvPolynomial (Fin n) k) (d : ℕ) : Type :=
  { p : (Fin n →₀ ℕ) × Fin s //
    (F p.2).totalDegree ≤ d ∧ p.1.sum (fun _ e => e) = d - (F p.2).totalDegree }

/-- **Macaulay matrices of a polynomial system.** Let `k` be a field, `n ≥ 1`, `m` a monomial
order on `k[x₁, …, xₙ]`, and `F = (f₁, …, fₛ)` nonzero polynomials of total degrees
`dᵢ = deg fᵢ ≥ 1`. For a degree bound `d` with `dᵢ ≤ d` for some `i` (equivalently
`d ≥ minᵢ dᵢ`):

* the affine Macaulay matrix `𝓜_{≤d}(F)` has one column for each monomial `u` of total degree
  at most `d`, listed without duplicates in strictly `m`-decreasing order with
  `p.1.1.length = Nat.choose (n + d) d`, and one row for each pair `(t, i)` with
  `deg t + dᵢ ≤ d`; its entry in row `(t, i)` and column `u` is the coefficient of `u` in
  `t * fᵢ`;
* when every `fᵢ` is homogeneous of degree `dᵢ`, the homogeneous Macaulay matrix `𝓜_d(F)`
  restricts columns to monomials of exact degree `d`, listed without duplicates in strictly
  `m`-decreasing order with `(p.2 h).1.length = Nat.choose (n + d - 1) d`, and rows to pairs
  `(t, i)` with `dᵢ ≤ d` and `deg t = d - dᵢ`, with the same entry rule.

D. Lazard, "Gröbner bases, Gaussian elimination and resolution of systems of algebraic
equations", EUROCAL 1983, LNCS 162, Springer, 1983, Section 2,
https://doi.org/10.1007/3-540-12868-9_99; M. Bardet, J.-C. Faugère, B. Salvy, "On the
complexity of the F₅ Gröbner basis algorithm", J. Symbolic Comput. 70, 2015, Section 2,
https://doi.org/10.1016/j.jsc.2014.09.025. -/
public def_wanted macaulayMatrix {k : Type*} [Field k] {n : ℕ} (hn : 1 ≤ n)
    (m : MonomialOrder (Fin n)) {s : ℕ} (F : Fin s → MvPolynomial (Fin n) k)
    (hF : ∀ i, F i ≠ 0) (hdeg : ∀ i, 1 ≤ (F i).totalDegree)
    (d : ℕ) (hd : ∃ i, (F i).totalDegree ≤ d) :
    { p : (List (AffineCol n d) × Matrix (AffineRow F d) (AffineCol n d) k) ×
        ((∀ i, (F i).IsHomogeneous ((F i).totalDegree)) →
          List (HomogeneousCol n d) × Matrix (HomogeneousRow F d) (HomogeneousCol n d) k) //
      (p.1.1.Nodup ∧
        p.1.1.length = Nat.choose (n + d) d ∧
        p.1.1.Pairwise (fun a b => m.toSyn b.val < m.toSyn a.val) ∧
        (∀ u, u ∈ p.1.1) ∧
        ∀ r c, p.1.2 r c =
          (MvPolynomial.monomial r.val.1 (1 : k) * F r.val.2).coeff c.val) ∧
      ∀ h : ∀ i, (F i).IsHomogeneous ((F i).totalDegree),
        (p.2 h).1.Nodup ∧
        (p.2 h).1.length = Nat.choose (n + d - 1) d ∧
        (p.2 h).1.Pairwise (fun a b => m.toSyn b.val < m.toSyn a.val) ∧
        (∀ u, u ∈ (p.2 h).1) ∧
        ∀ r c, (p.2 h).2 r c =
          (MvPolynomial.monomial r.val.1 (1 : k) * F r.val.2).coeff c.val }

end WantedExt.ComputerScience.MacaulayMatrixWanted
