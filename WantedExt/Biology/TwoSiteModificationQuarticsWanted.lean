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
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Set.Card

/-!
# Two-site modification steady states as two quartic equations

The linear-framework description retains arbitrary finite intermediate mechanisms and
product rebinding. The wanted reduction gives explicit polynomials and rational reconstruction.
-/

@[expose] public section

namespace WantedExt.Biology.TwoSiteModificationQuarticsWanted

open MvPolynomial
open scoped BigOperators

noncomputable section

/-- The four mechanisms are indexed as $S_0 \xrightarrow{E} S_1$, $S_1 \xrightarrow{E} S_2$,
$S_1 \xrightarrow{F} S_0$, $S_2 \xrightarrow{F} S_1$.
Each has finitely many intermediate complexes. The linear framework supplies coefficients
`a`, `b` for substrate and product input to each complex, and total catalytic efficiencies
`c`, `d` in the forward and reverse directions. -/
structure Mechanisms (n : Fin 4 → ℕ) where
  a : (r : Fin 4) → Fin (n r) → ℝ
  b : (r : Fin 4) → Fin (n r) → ℝ
  c : Fin 4 → ℝ
  d : Fin 4 → ℝ

/-- The source substrate form of each mechanism. -/
def sourceForm : Fin 4 → Fin 3 := ![0, 1, 1, 2]

/-- The product substrate form of each mechanism. -/
def productForm : Fin 4 → Fin 3 := ![1, 2, 0, 1]

/-- Reciprocal total generalized Michaelis–Menten constants for substrate input. -/
def kappaForward {n : Fin 4 → ℕ} (m : Mechanisms n) (r : Fin 4) : ℝ :=
  ∑ j, m.a r j

/-- Reciprocal total generalized Michaelis–Menten constants for product input. -/
def kappaReverse {n : Fin 4 → ℕ} (m : Mechanisms n) (r : Fin 4) : ℝ :=
  ∑ j, m.b r j

/-- Irreversible catalysis with nonnegative input coefficients, a nonzero substrate input
to each mechanism, and no unreachable intermediate complexes. Product input may be present. -/
def IsAdmissible {n : Fin 4 → ℕ} (m : Mechanisms n) : Prop :=
  (∀ r j, 0 ≤ m.a r j ∧ 0 ≤ m.b r j ∧ 0 < m.a r j + m.b r j) ∧
    (∀ r, 0 < kappaForward m r ∧ 0 < m.c r ∧ m.d r = 0)

/-- Strong irreversibility in the linear-framework description: no complex has product input. -/
def StronglyIrreversible {n : Fin 4 → ℕ} (m : Mechanisms n) (r : Fin 4) : Prop :=
  ∀ j, m.b r j = 0

/-- Free substrate forms, free enzymes, and every intermediate complex concentration. -/
structure State (n : Fin 4 → ℕ) where
  s : Fin 3 → ℝ
  e : ℝ
  f : ℝ
  y : (r : Fin 4) → Fin (n r) → ℝ

/-- The free enzyme acting in a mechanism. -/
def freeEnzyme {n : Fin 4 → ℕ} (x : State n) (r : Fin 4) : ℝ :=
  if r < 2 then x.e else x.f

/-- The net catalytic rate of a mechanism, including its reverse catalytic efficiency. -/
def flux {n : Fin 4 → ℕ} (m : Mechanisms n) (x : State n) (r : Fin 4) : ℝ :=
  freeEnzyme x r * (m.c r * x.s (sourceForm r) - m.d r * x.s (productForm r))

/-- The substrate formation rates after applying the linear-framework complex equations. -/
def substrateField {n : Fin 4 → ℕ} (m : Mechanisms n) (x : State n) : Fin 3 → ℝ :=
  ![-flux m x 0 + flux m x 2,
    flux m x 0 - flux m x 1 - flux m x 2 + flux m x 3,
    flux m x 1 - flux m x 3]

/-- Steady state in the linear-framework description: each complex has its prescribed
linear concentration, and all three substrate formation rates vanish. -/
def IsSteady {n : Fin 4 → ℕ} (m : Mechanisms n) (x : State n) : Prop :=
  (∀ r j, x.y r j = freeEnzyme x r *
    (m.a r j * x.s (sourceForm r) + m.b r j * x.s (productForm r))) ∧
    ∀ i, substrateField m x i = 0

/-- All species concentrations are strictly positive. -/
def IsPositive {n : Fin 4 → ℕ} (x : State n) : Prop :=
  (∀ i, 0 < x.s i) ∧ 0 < x.e ∧ 0 < x.f ∧ ∀ r j, 0 < x.y r j

/-- Conservation of both enzymes and substrate, counting one substrate in each complex. -/
def HasTotals {n : Fin 4 → ℕ} (x : State n) (Etot Ftot Stot : ℝ) : Prop :=
  x.e + (∑ j, x.y 0 j) + (∑ j, x.y 1 j) = Etot ∧
    x.f + (∑ j, x.y 2 j) + (∑ j, x.y 3 j) = Ftot ∧
    (∑ i, x.s i) + (∑ r, ∑ j, x.y r j) = Stot

/-- The eight dimensionless mechanism parameters and three dimensionless total ratios. -/
structure Parameters where
  alpha : ℝ
  beta : ℝ
  epsilon : Fin 3 → ℝ
  phi : Fin 3 → ℝ
  sigma : ℝ
  lambda : ℝ
  zeta : ℝ

/-- The parameters obtained from generalized efficiencies, binding constants, and totals. -/
def parameters {n : Fin 4 → ℕ} (m : Mechanisms n) (Etot Ftot Stot : ℝ) : Parameters where
  alpha := m.c 0 / m.c 2
  beta := m.c 1 / m.c 3
  epsilon := ![kappaForward m 0 * Etot,
    (kappaReverse m 0 + kappaForward m 1) * Etot, kappaReverse m 1 * Etot]
  phi := ![kappaReverse m 2 * Ftot,
    (kappaForward m 2 + kappaReverse m 3) * Ftot, kappaForward m 3 * Ftot]
  sigma := Stot / Etot
  lambda := Stot / Ftot
  zeta := Etot / Ftot

/-- Homogeneous numerators $v^2$, $\alpha\zeta uv$, $\alpha\beta\zeta^2u^2$ for the three free
substrate forms, as polynomials in the free-enzyme fractions $u$ and $v$. -/
def substrateNumerator (p : Parameters) : Fin 3 → MvPolynomial (Fin 2) ℝ :=
  ![X 1 ^ 2, C (p.alpha * p.zeta) * X 0 * X 1,
    C (p.alpha * p.beta * p.zeta ^ 2) * X 0 ^ 2]

/-- The quadratic binding numerators
$A_E = \epsilon_0 v^2 + \epsilon_1\alpha\zeta uv + \epsilon_2\alpha\beta\zeta^2u^2$ and
$A_F = \phi_0 v^2 + \phi_1\alpha\zeta uv + \phi_2\alpha\beta\zeta^2u^2$. -/
def bindingNumerator (p : Parameters) (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  ∑ j, C (if i = 0 then p.epsilon j else p.phi j) * substrateNumerator p j

/-- The common substrate-conservation denominator $D = B + uA_E + vA_F$, where
$B = v^2 + \alpha\zeta uv + \alpha\beta\zeta^2u^2$ is the sum of the three substrate numerators. -/
def denominator (p : Parameters) : MvPolynomial (Fin 2) ℝ :=
  (∑ j, substrateNumerator p j) + X 0 * bindingNumerator p 0 + X 1 * bindingNumerator p 1

/-- The two enzyme-conservation polynomials $(1-u)D-\sigma uA_E$ and $(1-v)D-\lambda vA_F$.
Their coefficients depend only on `p`. -/
def quartic (p : Parameters) (i : Fin 2) : MvPolynomial (Fin 2) ℝ :=
  (1 - X i) * denominator p -
    C (if i = 0 then p.sigma else p.lambda) * X i * bindingNumerator p i

/-- Evaluation of a bivariate polynomial at the free-enzyme fractions $(u,v)$. -/
def value (q : MvPolynomial (Fin 2) ℝ) (u v : ℝ) : ℝ :=
  eval ![u, v] q

/-- Polynomial numerator for an individual intermediate complex. Its coefficients also use
the mechanism-specific linear-framework coefficients, which are fixed before solving. -/
def complexNumerator {n : Fin 4 → ℕ} (m : Mechanisms n) (p : Parameters)
    (Etot Ftot Stot : ℝ) (r : Fin 4) (j : Fin (n r)) : MvPolynomial (Fin 2) ℝ :=
  C (Stot * if r < 2 then Etot else Ftot) * X (if r < 2 then 0 else 1) *
    (C (m.a r j) * substrateNumerator p (sourceForm r) +
      C (m.b r j) * substrateNumerator p (productForm r))

/-- Rational reconstruction of every concentration from $(u,v)$. -/
def reconstruct {n : Fin 4 → ℕ} (m : Mechanisms n) (Etot Ftot Stot u v : ℝ) : State n :=
  let p := parameters m Etot Ftot Stot
  let D := value (denominator p) u v
  { s := fun i => Stot * value (substrateNumerator p i) u v / D
    e := Etot * u
    f := Ftot * v
    y := fun r j => value (complexNumerator m p Etot Ftot Stot r j) u v / D }

/-- Biologically meaningful roots of the two conservation equations. -/
def positiveRoots (p : Parameters) : Set (ℝ × ℝ) :=
  {z | 0 < z.1 ∧ z.1 < 1 ∧ 0 < z.2 ∧ z.2 < 1 ∧
    value (quartic p 0) z.1 z.2 = 0 ∧ value (quartic p 1) z.1 z.2 = 0}

/-- Positive steady states in a fixed conservation class. -/
def positiveSteadyStates {n : Fin 4 → ℕ} (m : Mechanisms n) (Etot Ftot Stot : ℝ) :
    Set (State n) :=
  {x | IsPositive x ∧ IsSteady m x ∧ HasTotals x Etot Ftot Stot}

/-- **Two-site modification steady states as two quartic equations.** For arbitrary finite
sequential distributive mechanisms, use their linear-framework description: each intermediate
is linear in free enzyme times substrate and product, with nonnegative coefficients, positive
total substrate input and forward catalytic efficiency, and zero reverse catalytic efficiency.
The positivity condition on each coefficient pair excludes unreachable complexes. This class is
wider than the source's: for its reasonable mechanisms every substrate coefficient is positive and
a mechanism's product coefficients are all positive or all zero (Materials and methods, "Derivation
of Eq 10"). The source does not prove the statement for the wider class.
All three conserved totals are positive.

Zero substrate formation gives the two loop-flux ratios. Substrate conservation gives the
displayed rational reconstruction, with positive denominator. Enzyme conservation is equivalent
to the two displayed polynomials of total degree exactly four, including the strongly
irreversible cases. Reconstruction and taking free-enzyme fractions are inverse bijections
between positive steady states and roots in `(0,1)²`; every individual complex is recovered
using its own fixed linear-framework coefficients. The four mandatory binding parameters are
positive, and the two optional ones vanish precisely in the indicated no-product-input cases.
The total ratios satisfy `λ = σζ`.

Equality of the two sets' cardinalities also gives the source's one-solution (monostability)
and three-solution (bistability) counting convention. It does not assert a dynamical stability
criterion from the polynomial reduction alone.

Source: K.-M. Nam, B. M. Gyori, S. V. Amethyst, D. J. Bates, J. Gunawardena,
"Robustness and parameter geography in post-translational modification systems",
PLoS Computational Biology 16(5) (2020), e1007573, Results, "Steady-state polynomial equations"
(Eqs. 2–10), "The strongly irreversible case", and Materials and methods, "Derivation of Eq 10".
https://doi.org/10.1371/journal.pcbi.1007573 -/
theorem_wanted steadyStates_equiv_quartic_roots {n : Fin 4 → ℕ} (m : Mechanisms n)
    (hm : IsAdmissible m) (Etot Ftot Stot : ℝ)
    (hE : 0 < Etot) (hF : 0 < Ftot) (hS : 0 < Stot) :
    let p := parameters m Etot Ftot Stot
    (0 < p.alpha ∧ 0 < p.beta ∧
      0 < p.epsilon 0 ∧ 0 < p.epsilon 1 ∧ 0 ≤ p.epsilon 2 ∧
      0 ≤ p.phi 0 ∧ 0 < p.phi 1 ∧ 0 < p.phi 2) ∧
    (p.lambda = p.sigma * p.zeta) ∧
    (p.epsilon 2 = 0 ↔ StronglyIrreversible m 1) ∧
    (p.phi 0 = 0 ↔ StronglyIrreversible m 2) ∧
    (∀ i, (quartic p i).totalDegree = 4) ∧
    (∀ u v : ℝ, 0 < u → 0 < v → 0 < value (denominator p) u v) ∧
    (∀ x : State n, IsPositive x → IsSteady m x →
      x.s 1 = p.alpha * (x.e / x.f) * x.s 0 ∧
      x.s 2 = p.beta * (x.e / x.f) * x.s 1 ∧
      (∀ r, kappaForward m r * freeEnzyme x r * x.s (sourceForm r) +
        kappaReverse m r * freeEnzyme x r * x.s (productForm r) = ∑ j, x.y r j) ∧
      ((∑ i, x.s i) + (∑ r, ∑ j, x.y r j) = Stot →
        x = reconstruct m Etot Ftot Stot (x.e / Etot) (x.f / Ftot))) ∧
    (∀ u v : ℝ, 0 < u → u < 1 → 0 < v → v < 1 →
      (IsPositive (reconstruct m Etot Ftot Stot u v) ∧
        IsSteady m (reconstruct m Etot Ftot Stot u v) ∧
        HasTotals (reconstruct m Etot Ftot Stot u v) Etot Ftot Stot ↔
        value (quartic p 0) u v = 0 ∧ value (quartic p 1) u v = 0)) ∧
    Set.BijOn (fun x : State n => (x.e / Etot, x.f / Ftot))
      (positiveSteadyStates m Etot Ftot Stot) (positiveRoots p) ∧
    ((positiveSteadyStates m Etot Ftot Stot).encard = (positiveRoots p).encard)

end

end WantedExt.Biology.TwoSiteModificationQuarticsWanted
