/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Positive steady states of two-reaction mass-action systems

The complexes have nonnegative **real** coordinates, as in the source. The
integer-exponent polynomial-network API is not a replacement for this domain.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (3.1)–(3.5).
-/

@[expose] public section

namespace Domains.Biology.Dynamics.TwoReactionACR

/-- A complex, concentration, or reaction direction in the two species `X,Y`.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.1). -/
abbrev State := ℝ × ℝ

/-- The strictly positive concentration domain.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.3. -/
def Positive (x : State) : Prop := 0 < x.1 ∧ 0 < x.2

/-- A reaction with nonnegative real source and product complexes. A separate
nonzero-vector condition is used when applying the source's classification.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.1). -/
structure Reaction where
  src : State
  dst : State
  src_nonneg : 0 ≤ src.1 ∧ 0 ≤ src.2
  dst_nonneg : 0 ≤ dst.1 ∧ 0 ≤ dst.2

/-- Product minus reactant, in both species.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (3.1)–(3.3). -/
def vector (r : Reaction) : State := (r.dst.1 - r.src.1, r.dst.2 - r.src.2)

/-- The reaction monomial on positive concentrations, allowing real exponents.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (3.2)–(3.3). -/
noncomputable def monomial (c x : State) : ℝ := x.1 ^ c.1 * x.2 ^ c.2

/-- The mass-action field for two reactions, with the two rate constants shown
explicitly. The classification uses strictly positive constants.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (3.2)–(3.3). -/
noncomputable def field (r s : Reaction) (k l : ℝ) (x : State) : State :=
  let u := k * monomial r.src x
  let v := l * monomial s.src x
  (u * (vector r).1 + v * (vector s).1, u * (vector r).2 + v * (vector s).2)

/-- A positive steady state of the specified mass-action field.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Definition 2.3. -/
def Steady (r s : Reaction) (k l : ℝ) (x : State) : Prop :=
  Positive x ∧ field r s k l x = (0, 0)

/-- The ordered source-complex difference (first minus second), which may
have either sign in each component.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.5). -/
def difference (r s : Reaction) : State := (r.src.1 - s.src.1, r.src.2 - s.src.2)

/-- The first reaction vector is minus `μ` times the second. In the source
both vectors are nonzero; the bare algebraic identity also permits two zeros.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.4), Theorem 3.5. -/
def OppositeAt (r s : Reaction) (μ : ℝ) : Prop :=
  (vector r).1 = -μ * (vector s).1 ∧ (vector r).2 = -μ * (vector s).2

/-- The ratio of the two positive monomials is the monomial of the difference.

Derived here by applying the real-power subtraction identity coordinatewise.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.5). -/
theorem monomial_difference (r s : Reaction) (x : State) (hx : Positive x) :
    monomial (difference r s) x = monomial r.src x / monomial s.src x := by
  unfold monomial difference
  rw [Real.rpow_sub hx.1, Real.rpow_sub hx.2, div_mul_div_comm]

private theorem monomial_pos (c x : State) (hx : Positive x) : 0 < monomial c x :=
  mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos hx.2 _)

/-- A positive equilibrium forces the two reaction vectors to be oppositely
proportional, with the multiplier given by the ratio of the two positive fluxes.

Derived here from cancellation in both components; no rank hypothesis is used.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, proof of Theorem 3.5. -/
theorem opposite_of_steady {r s : Reaction} {k l : ℝ} {x : State} (hk : 0 < k) (hl : 0 < l)
    (h : Steady r s k l x) : ∃ μ > (0 : ℝ), OppositeAt r s μ := by
  let u := k * monomial r.src x
  let v := l * monomial s.src x
  have hu : 0 < u := mul_pos hk (monomial_pos _ _ h.1)
  have hv : 0 < v := mul_pos hl (monomial_pos _ _ h.1)
  refine ⟨v / u, div_pos hv hu, ?_, ?_⟩
  · have h₁ := congrArg Prod.fst h.2
    change u * (vector r).1 + v * (vector s).1 = 0 at h₁
    field_simp [hu.ne']
    nlinarith only [h₁]
  · have h₂ := congrArg Prod.snd h.2
    change u * (vector r).2 + v * (vector s).2 = 0 at h₂
    field_simp [hu.ne']
    nlinarith only [h₂]

/-- With antiparallel vectors and a nonzero second vector, the positive
steady-state locus is exactly the binomial curve with the indicated ratio.

Derived here by factoring out the reaction direction and dividing only by
positive rates, concentrations and the proportionality constant.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (3.4)–(3.5). -/
theorem steady_iff_binomial {r s : Reaction} {k l μ : ℝ} (hk : 0 < k)
    (hμ : 0 < μ) (hvs : vector s ≠ (0, 0)) (hop : OppositeAt r s μ)
    {x : State} (hx : Positive x) :
    Steady r s k l x ↔ monomial (difference r s) x = l / (μ * k) := by
  have hr : 0 < μ * k := mul_pos hμ hk
  have hv := monomial_pos s.src x hx
  let d := l * monomial s.src x - μ * k * monomial r.src x
  have hf : field r s k l x = (d * (vector s).1, d * (vector s).2) := by
    apply Prod.ext <;> simp only [field, hop.1, hop.2, d] <;> ring
  have hd : field r s k l x = (0, 0) ↔ d = 0 := by
    rw [hf]
    constructor
    · intro h
      by_contra hn
      exact hvs (Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hn)
        ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hn))
    · intro h
      simp [h]
  rw [Steady, and_iff_right hx, hd, monomial_difference r s x hx]
  unfold d
  rw [div_eq_div_iff hv.ne' hr.ne', sub_eq_zero]
  exact ⟨fun h => by linarith only [h], fun h => by linarith only [h]⟩

/-- Two zero reaction vectors make the whole positive orthant steady. This
case is outside the source's nontrivial-reaction assumptions.

Derived here by direct evaluation of the field.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (3.2)–(3.3). -/
theorem steady_iff_of_zero_vectors {r s : Reaction} (hr : vector r = (0, 0))
    (hs : vector s = (0, 0)) (k l : ℝ) (x : State) : Steady r s k l x ↔ Positive x := by
  simp [Steady, field, hr, hs]

/-- One zero vector and one nonzero vector cannot balance at positive rates
and concentrations.

Derived here by ruling out a positive proportionality multiplier.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, proof of Theorem 3.2. -/
theorem not_steady_of_one_zero {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (hr : vector r = (0, 0)) (hs : vector s ≠ (0, 0)) (x : State) : ¬ Steady r s k l x := by
  intro h
  obtain ⟨μ, hμ, h₁, h₂⟩ := opposite_of_steady hk hl h
  rw [hr] at h₁ h₂
  exact hs (Prod.ext ((mul_eq_zero.mp h₁.symm).resolve_left (neg_ne_zero.mpr hμ.ne'))
    ((mul_eq_zero.mp h₂.symm).resolve_left (neg_ne_zero.mpr hμ.ne')))

/-- The signed area of the two reaction vectors, nonzero exactly when their
stoichiometric directions are linearly independent in the plane.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Section 4. -/
def determinant (r s : Reaction) : ℝ :=
  (vector r).1 * (vector s).2 - (vector r).2 * (vector s).1

/-- Independent reaction vectors preclude positive steady states at every
positive rate pair, whether or not a coordinate line is invariant.

Derived here from necessary cancellation and the planar determinant.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Theorem 3.5, Section 4. -/
theorem not_steady_of_independent {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l)
    (h : determinant r s ≠ 0) (x : State) : ¬ Steady r s k l x := by
  intro hx
  obtain ⟨μ, -, h₁, h₂⟩ := opposite_of_steady hk hl hx
  apply h
  rw [determinant, h₁, h₂]
  ring

/-- The complete positive steady-state locus, allowing the two zero-vector
edge case. With a nonzero reaction, only the binomial case can occur.

Derived here by separating the zero vector case before dividing by fluxes.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (3.2)–(3.5). -/
theorem steady_locus {r s : Reaction} {k l : ℝ} (hk : 0 < k) (hl : 0 < l) (x : State) :
    Steady r s k l x ↔ Positive x ∧
      ((vector r = (0, 0) ∧ vector s = (0, 0)) ∨
        vector s ≠ (0, 0) ∧ ∃ μ > (0 : ℝ), OppositeAt r s μ ∧
          monomial (difference r s) x = l / (μ * k)) := by
  constructor
  · intro h
    refine ⟨h.1, ?_⟩
    obtain ⟨μ, hm, hop⟩ := opposite_of_steady hk hl h
    by_cases hs : vector s = (0, 0)
    · left
      refine ⟨Prod.ext ?_ ?_, hs⟩
      · simpa only [hs, mul_zero] using hop.1
      · simpa only [hs, mul_zero] using hop.2
    · exact .inr ⟨hs, μ, hm, hop, (steady_iff_binomial hk hm hs hop h.1).mp h⟩
  · rintro ⟨hx, h | ⟨hs, μ, hm, hop, h⟩⟩
    · exact (steady_iff_of_zero_vectors h.1 h.2 k l x).mpr hx
    · exact (steady_iff_binomial hk hm hs hop hx).mpr h

/-- A reaction of the existing two-species, two-reaction polynomial network
viewed as a real-complex reaction with integral coordinates.

Derived here as the natural-coordinate embedding of the pinned CRNT model.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eq. (3.1). -/
def ofPolynomial (N : MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork (Fin 2) (Fin 2))
    (j : Fin 2) : Reaction where
  src := (N.src j 0, N.src j 1)
  dst := (N.prod j 0, N.prod j 1)
  src_nonneg := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩
  dst_nonneg := ⟨Nat.cast_nonneg _, Nat.cast_nonneg _⟩

/-- With integral complexes, the real-power model agrees exactly with the
existing polynomial mass-action field in both coordinates.

Derived here by expanding the two finite sums and products and converting
natural exponents to real exponents.

Source: Joshi and Craciun, <https://arxiv.org/abs/2201.08428v3>, Eqs. (3.2)–(3.3). -/
theorem field_ofPolynomial
    (N : MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork (Fin 2) (Fin 2))
    (k x : Fin 2 → ℝ) :
    field (ofPolynomial N 0) (ofPolynomial N 1) (k 0) (k 1) (x 0, x 1) =
      (N.massActionField k x 0, N.massActionField k x 1) := by
  apply Prod.ext <;> simp only [field, ofPolynomial, vector, monomial,
    MathlibExt.Biology.Dynamics.ComplexBalanced.ReactionNetwork.massActionField,
    Fin.sum_univ_two, Fin.prod_univ_two, Real.rpow_natCast]

end Domains.Biology.Dynamics.TwoReactionACR
