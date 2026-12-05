/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

@[expose] public section

namespace WantedExt.Biology.JointRNAInteractionWanted

open Filter Topology Asymptotics

/-- All possible interior arcs on a strand of length `n`: pairs `(i, j)` with `i + 2 ≤ j`
(arc-length at least `2`) and both endpoints below `n` (positions are `0`-based). -/
def allIntArcs (n : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range n) ×ˢ (Finset.range n)).filter fun p => p.1 + 2 ≤ p.2

/-- All possible exterior arcs between strands of lengths `n` and `m`. -/
def allExtArcs (n m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n) ×ˢ (Finset.range m)

/-- Interior arcs use distinct endpoints: no two distinct arcs share an endpoint. -/
def endpointsUniqueInt (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2

/-- Exterior arcs use distinct endpoints on each strand. -/
def endpointsUniqueExt (E : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p ≠ q → p.1 ≠ q.1 ∧ p.2 ≠ q.2

/-- Interior and exterior arcs use disjoint endpoints: no `R` position lies in both an
interior `R` arc and an exterior arc, and likewise on `S`. -/
def endpointsDisjoint (A B E : Finset (ℕ × ℕ)) : Prop :=
  (∀ p ∈ A, ∀ e ∈ E, p.1 ≠ e.1 ∧ p.2 ≠ e.1) ∧
    (∀ q ∈ B, ∀ e ∈ E, q.1 ≠ e.2 ∧ q.2 ≠ e.2)

/-- Interior arcs are noncrossing: two distinct arcs are disjoint or nested. -/
def noncrossingInt (A : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ A, p ≠ q →
    (p.2 < q.1 ∨ q.2 < p.1 ∨ (p.1 < q.1 ∧ q.2 < p.2) ∨ (q.1 < p.1 ∧ p.2 < q.2))

/-- Exterior arcs are noncrossing: they preserve order across the two strands. -/
def noncrossingExt (E : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ E, ∀ q ∈ E, p ≠ q → ((p.1 < q.1 ∧ p.2 < q.2) ∨ (q.1 < p.1 ∧ q.2 < p.2))

/-- Exterior arcs enclosed by the `R` arc `p`: those whose `R` endpoint lies strictly
inside `p`. These are the descendants of `p`. -/
def descR (p : ℕ × ℕ) (E : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  E.filter fun e => p.1 < e.1 ∧ e.1 < p.2

/-- Exterior arcs enclosed by the `S` arc `q`: the descendants of `q`. -/
def descS (q : ℕ × ℕ) (E : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  E.filter fun e => q.1 < e.2 ∧ e.2 < q.2

/-- Two interior arcs on different strands are dependent when they share a descendant
exterior arc. -/
def dependent (p q : ℕ × ℕ) (E : Finset (ℕ × ℕ)) : Prop :=
  ∃ e ∈ E, (p.1 < e.1 ∧ e.1 < p.2) ∧ (q.1 < e.2 ∧ e.2 < q.2)

/-- Zigzag-free: the descendant sets of any two dependent interior arcs are nested, so no
zigzag pair occurs. -/
def zigzagFree (A B E : Finset (ℕ × ℕ)) : Prop :=
  ∀ p ∈ A, ∀ q ∈ B, dependent p q E → (descR p E ⊆ descS q E ∨ descS q E ⊆ descR p E)

/-- Forward run of the interior arc `p`: `k` is counted when `(p.1 + j, p.2 - j)` is an arc
for every `j ≤ k`. -/
def fwRunInt (p : ℕ × ℕ) (A : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range (p.2 + 1)).filter fun k =>
    ∀ j ∈ Finset.range (k + 1), (p.1 + j, p.2 - j) ∈ A

/-- Backward run of the interior arc `p`: `k` is counted when `(p.1 - j, p.2 + j)` is an arc
for every `j ≤ k`. The range keeps `j ≤ p.1`, so the subtraction is exact. -/
def bwRunInt (p : ℕ × ℕ) (A : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range (p.1 + 1)).filter fun k =>
    ∀ j ∈ Finset.range (k + 1), (p.1 - j, p.2 + j) ∈ A

/-- Interior stack length of `p`: the forward plus the backward run, minus one for the
double-counted `p`. -/
def stackLenInt (p : ℕ × ℕ) (A : Finset (ℕ × ℕ)) : ℕ :=
  (fwRunInt p A).card + (bwRunInt p A).card - 1

/-- Forward run of the exterior arc `e`: `k` is counted when `(e.1 + j, e.2 + j)` is an arc
for every `j ≤ k`. -/
def fwRunExt (e : ℕ × ℕ) (E : Finset (ℕ × ℕ)) (n m : ℕ) : Finset ℕ :=
  (Finset.range (n + m + 1)).filter fun k =>
    ∀ j ∈ Finset.range (k + 1), (e.1 + j, e.2 + j) ∈ E

/-- Backward run of the exterior arc `e`. The range keeps `j ≤ min e.1 e.2`, so both
subtractions are exact. -/
def bwRunExt (e : ℕ × ℕ) (E : Finset (ℕ × ℕ)) : Finset ℕ :=
  (Finset.range (min e.1 e.2 + 1)).filter fun k =>
    ∀ j ∈ Finset.range (k + 1), (e.1 - j, e.2 - j) ∈ E

/-- Exterior stack length of `e`. -/
def stackLenExt (e : ℕ × ℕ) (E : Finset (ℕ × ℕ)) (n m : ℕ) : ℕ :=
  (fwRunExt e E n m).card + (bwRunExt e E).card - 1

/-- `σ`-canonical: every interior stack and every exterior stack has length at least `σ`. -/
def sigmaCanonical (σ : ℕ) (A B E : Finset (ℕ × ℕ)) (n m : ℕ) : Prop :=
  (∀ p ∈ A, σ ≤ stackLenInt p A) ∧
    (∀ q ∈ B, σ ≤ stackLenInt q B) ∧
    ∀ e ∈ E, σ ≤ stackLenExt e E n m

/-- A `σ`-canonical joint structure on strands of lengths `n` and `m`: a zigzag-free
pre-structure (noncrossing interior and exterior arcs with unique endpoints) whose stacks
all have length at least `σ` and whose interior arcs all have arc-length at least `2`. -/
def isJoint (σ n m : ℕ) (A B E : Finset (ℕ × ℕ)) : Prop :=
  endpointsUniqueInt A ∧ endpointsUniqueInt B ∧ endpointsUniqueExt E ∧
    endpointsDisjoint A B E ∧ noncrossingInt A ∧ noncrossingInt B ∧ noncrossingExt E ∧
    zigzagFree A B E ∧ sigmaCanonical σ A B E n m

open Classical in
/-- All `σ`-canonical joint structures on strands of lengths `n` and `m`, as triples of
interior-`R`, interior-`S` and exterior arc sets. -/
noncomputable def jointStructs (σ n m : ℕ) :
    Finset ((Finset (ℕ × ℕ) × Finset (ℕ × ℕ)) × Finset (ℕ × ℕ)) :=
  (((allIntArcs n).powerset ×ˢ (allIntArcs m).powerset) ×ˢ
    (allExtArcs n m).powerset).filter fun p =>
    match p with
    | ((A, B), E) => isJoint σ n m A B E

/-- `J_σ(s)`: the number of `σ`-canonical joint structures of total length `s`, summed over
the splits `n + m = s` of the two strands. -/
noncomputable def jointCount (σ s : ℕ) : ℕ :=
  ∑ n ∈ Finset.range (s + 1), (jointStructs σ n (s - n)).card

/-- The Catalan generating function `F(z) = (1 - √(1 - 4z)) / (2z)`, totalized at `z = 0`. -/
noncomputable def catF (z : ℝ) : ℝ := (1 - Real.sqrt (1 - 4 * z)) / (2 * z)

/-- `u_σ(z) = z ^ (2σ - 2) / (z ^ (2σ) - z ^ 2 + 1)`. -/
noncomputable def uFun (σ : ℕ) (z : ℝ) : ℝ := z ^ (2 * σ - 2) / (z ^ (2 * σ) - z ^ 2 + 1)

/-- `T_σ(z)`, the generating function of `σ`-canonical secondary structures, through its
closed form in `u_σ` and `F`. -/
noncomputable def secGF (σ : ℕ) (z : ℝ) : ℝ :=
  1 / (uFun σ z * z ^ 2 - z + 1) *
    catF ((Real.sqrt (uFun σ z) * z / (uFun σ z * z ^ 2 - z + 1)) ^ 2)

/-- `U(z)`, the diagonal shape generating function `G(z, z, z)`, through its closed form. -/
noncomputable def shapeU (z : ℝ) : ℝ :=
  (1 + 3 * z + z ^ 2 - Real.sqrt (1 - 2 * z - 9 * z ^ 2 - 10 * z ^ 3 - 3 * z ^ 4)) /
    (2 * z * (z + 2))

/-- `ζ(z) = z ^ (2σ) T_σ(z) ^ 2 / (1 - z ^ 2 - z ^ (2σ) (T_σ(z) ^ 2 - 1))`. -/
noncomputable def zetaFun (σ : ℕ) (z : ℝ) : ℝ :=
  z ^ (2 * σ) * (secGF σ z) ^ 2 / (1 - z ^ 2 - z ^ (2 * σ) * ((secGF σ z) ^ 2 - 1))

/-- `J_σ(z)`, the generating function of `σ`-canonical joint structures by total length. -/
noncomputable def jointGF (σ : ℕ) (z : ℝ) : ℝ :=
  ∑' s : ℕ, (jointCount σ s : ℝ) * z ^ s

/-- The shape discriminant `1 - 2z - 9z ^ 2 - 10z ^ 3 - 3z ^ 4` whose smallest positive root
is the dominant singularity `ρ` of `U`. -/
def shapePoly (z : ℝ) : ℝ := 1 - 2 * z - 9 * z ^ 2 - 10 * z ^ 3 - 3 * z ^ 4

/-- `ρ`, the dominant singularity of `U`: the smallest positive root of `shapePoly`. -/
noncomputable def rho : ℝ := sInf {z : ℝ | 0 < z ∧ shapePoly z = 0}

/-- `γ_σ`: the smallest positive solution of `ζ(z) = ρ`. -/
noncomputable def gamma (σ : ℕ) : ℝ := sInf {z : ℝ | 0 < z ∧ zetaFun σ z = rho}

/-- Numerator of `ζ` as a rational function of `z` and `T`: `z ^ (2σ) T ^ 2`. -/
def zetaNum (σ : ℕ) (z T : ℝ) : ℝ := z ^ (2 * σ) * T ^ 2

/-- Denominator of `ζ` as a rational function of `z` and `T`. -/
def zetaDen (σ : ℕ) (z T : ℝ) : ℝ := 1 - z ^ 2 - z ^ (2 * σ) * (T ^ 2 - 1)

/-- Cleared-denominator quadratic coefficient of the shape equation at `w = N / D`. -/
def shapeA (N D : ℝ) : ℝ := N ^ 3 + 3 * N ^ 2 * D + 2 * N * D ^ 2

/-- Cleared-denominator linear coefficient (negated) of the shape equation at `w = N / D`. -/
def shapeB (N D : ℝ) : ℝ := N ^ 3 + 4 * N ^ 2 * D + 4 * N * D ^ 2 + D ^ 3

/-- Cleared-denominator constant coefficient of the shape equation at `w = N / D`. -/
def shapeC (N D : ℝ) : ℝ := (D + N) ^ 3

/-- Explicit quadratic relation for `J` over `(z, T)`: clearing denominators in the shape
equation at `w = ζ` with `W = J / T ^ 2` gives `ÃJ ^ 2 - B̃T ^ 2J + C̃T ^ 4 = 0`. -/
def jointQuad (σ : ℕ) (z T J : ℝ) : ℝ :=
  shapeA (zetaNum σ z T) (zetaDen σ z T) * J ^ 2 -
    shapeB (zetaNum σ z T) (zetaDen σ z T) * T ^ 2 * J +
    shapeC (zetaNum σ z T) (zetaDen σ z T) * T ^ 4

/-- **Asymptotic enumeration of joint RNA–RNA interaction structures (Li–Reidys).**
For `σ ≥ 1`, the generating function of `σ`-canonical joint structures by total length is
`J_σ(z) = T_σ(z) ^ 2 U(ζ(z))`; it is quadratic over the field generated by `z` and `T_σ(z)`,
hence of degree at most `4` over the rational functions. For `1 ≤ σ ≤ 9`,
`J_σ(s) ~ c_σ s ^ (-3 / 2) γ_σ ^ (-s)` with `γ_σ` the smallest positive solution of
`ζ(z) = ρ`; numerically `ρ ≈ 0.22144`, `γ_1⁻¹ ≈ 3.48766`, `γ_2⁻¹ ≈ 2.24338`,
`γ_3⁻¹ ≈ 1.86724`, `c_1 ≈ 1.6527921` and `c_2 ≈ 4.3011932`.
The generating-function identity is stated as agreement of the summed series with the closed
form on an interval `(0, ε)`; each `≈` is recorded as an absolute-error bound below
`1 / 10000`; the degree bound uses polynomial (hence rational) coefficients. Positions are
`0`-based and total length `s` sums over the strand splits `n + m = s`. Division and square
roots are totalized; the claims are made where the closed forms are bona fide.

Source: Thomas J. X. Li and Christian M. Reidys, "Combinatorics of RNA-RNA interaction",
arXiv:1006.2924 (2010), Section 2, Definition 2, Proposition 2, Theorems 3–6 and Corollary 1,
https://doi.org/10.48550/arXiv.1006.2924. -/
public theorem_wanted joint_generating_function_and_asymptotics :
    (0 < rho ∧ shapePoly rho = 0 ∧
      (∀ z : ℝ, 0 < z → z < rho → shapePoly z ≠ 0) ∧
      |rho - 0.22144| < 1 / 10000)
    ∧ (∀ σ : ℕ, 1 ≤ σ →
      ∃ ε : ℝ, 0 < ε ∧
        (∀ z : ℝ, 0 < z → z < ε →
          jointGF σ z = (secGF σ z) ^ 2 * shapeU (zetaFun σ z)) ∧
        (∀ z : ℝ, 0 < z → z < ε →
          jointQuad σ z (secGF σ z) (jointGF σ z) = 0 ∧
          shapeA (zetaNum σ z (secGF σ z)) (zetaDen σ z (secGF σ z)) ≠ 0) ∧
        ∃ Q : Polynomial (Polynomial ℚ), Q ≠ 0 ∧ Q.natDegree ≤ 4 ∧
          ∀ z ∈ Set.Ioo 0 ε,
            Q.sum (fun k c => Polynomial.eval₂ (Rat.castHom ℝ) z c * jointGF σ z ^ k) = 0)
    ∧ (∀ σ : ℕ, 1 ≤ σ → σ ≤ 9 →
      0 < gamma σ ∧ zetaFun σ (gamma σ) = rho ∧
      (∀ z : ℝ, 0 < z → z < gamma σ → zetaFun σ z ≠ rho))
    ∧ |(gamma 1)⁻¹ - 3.48766| < 1 / 10000 ∧
      |(gamma 2)⁻¹ - 2.24338| < 1 / 10000 ∧
      |(gamma 3)⁻¹ - 1.86724| < 1 / 10000
    ∧ ∃ c : ℕ → ℝ,
      (∀ σ : ℕ, 1 ≤ σ → σ ≤ 9 → 0 < c σ ∧
        (fun s : ℕ => (jointCount σ s : ℝ)) ~[atTop]
          fun s : ℕ => c σ * (s : ℝ) ^ (-(3 / 2 : ℝ)) * (gamma σ)⁻¹ ^ s) ∧
      |c 1 - 1.6527921| < 1 / 10000 ∧ |c 2 - 4.3011932| < 1 / 10000

end WantedExt.Biology.JointRNAInteractionWanted
