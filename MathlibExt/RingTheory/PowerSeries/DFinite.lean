/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Localization.Integer
import Mathlib.Tactic

/-!
# D-finite formal power series

A formal power series `y` over a field `K` is D-finite (differentiably finite, or holonomic) of
order at most `r` when it satisfies a linear differential equation
`p r y⁽ʳ⁾ + ⋯ + p 1 y' + p 0 y = 0` with polynomial coefficients and `p r ≠ 0`
(`PowerSeries.IsDFiniteOfOrder`), and D-finite when it is so for some `r`
(`PowerSeries.IsDFinite`). Here `y⁽ʲ⁾ = (⇑d⁄dX)^[j] y` is the `j`-th formal derivative, Mathlib's
`PowerSeries.derivative` iterated.

The field `K((x))` of formal Laurent series contains the field `K(x)` of rational functions, so it
is a `K(x)`-vector space. A power series is D-finite exactly when its derivatives `y⁽ᵐ⁾`, `m ∈ ℕ`,
span a finite-dimensional `K(x)`-subspace of `K((x))`, and then the dimension of that subspace is
the least order `r` of an equation as above.

## Main definitions

* `PowerSeries.IsDFiniteOfOrder y r`: `y` satisfies an equation of order `r` with `p r ≠ 0`.
* `PowerSeries.IsDFinite y`: `y` satisfies such an equation of some order.

## Main results

* `PowerSeries.isDFiniteOfOrder_of_le`: an equation of order `e ≤ r` gives one of order `r`, so
  `IsDFiniteOfOrder y r` holds for every `r` at least the order of some equation for `y`.
* `PowerSeries.isDFinite_iff_exists_sum_eq_zero`: `y` is D-finite if and only if some nonzero
  linear differential operator with polynomial coefficients annihilates it.
* `PowerSeries.isDFinite_iff_finiteDimensional`: `y` is D-finite if and only if the
  `K(x)`-span of its derivatives in `K((x))` is finite-dimensional.
* `PowerSeries.isLeast_finrank_span_iterate_derivative`: for a D-finite `y`, the dimension of
  that span is the least order of an equation for `y`.
* `PowerSeries.isDFiniteOfOrder_of_charP`: over a field of prime characteristic `p` every power
  series is D-finite of order at most `p`, as its `p`-th derivative vanishes.

## Implementation notes

The definitions and results hold over any field. Stanley works over `ℂ`, noting that virtually
all of his paper holds over any field of characteristic zero; in prime characteristic `p` the
notion is trivial, as `isDFiniteOfOrder_of_charP` shows. Stanley defines D-finite power series by
the finite dimension of the span of their derivatives (Definition 1.1) and characterizes them by
equations (2) whose polynomial coefficients are not all zero (Theorem 1.2 (iii)). Here they are
defined by an equation whose leading coefficient is nonzero, and the other two forms are
`isDFinite_iff_finiteDimensional` and `isDFinite_iff_exists_sum_eq_zero`. The vector-space
structure of `K((x))` over `K(x)` is Mathlib's scoped instance `RatFunc.liftAlgebra`, which
`open scoped RatFunc` provides.

In the proof, a polynomial `q` acts on power series by multiplication. If `y` satisfies an
equation of order `r` with leading coefficient `q`, then the `K[x]`-span `M` of
`y, y', …, y⁽ʳ⁻¹⁾` satisfies `q D(M) ⊆ M`, so every derivative `y⁽ᵐ⁾` has a multiple `qᵏ y⁽ᵐ⁾`
in `M`, which places `y⁽ᵐ⁾` in the `K(x)`-span of `y, …, y⁽ʳ⁻¹⁾`. Conversely, a linear relation
over `K(x)` among `y, …, y⁽ⁿ⁾` becomes an equation with polynomial coefficients once its
denominators are cleared.

## References

* R. P. Stanley, "Differentiably finite power series", Europ. J. Combin. 1 (1980) 175–188,
  Definition 1.1 and Theorem 1.2 with its proof (pp. 175–176).
-/

@[expose] public section

set_option autoImplicit false

open Polynomial LaurentSeries
open scoped RatFunc

namespace PowerSeries

variable {K : Type*} [Field K]

/-- **D-finite power series of order at most `r`.** For a field `K`, a power series `y` over `K`
and a natural number `r`, there are polynomials `p 0, …, p r` over `K` with `p r ≠ 0` such that
`p r y⁽ʳ⁾ + ⋯ + p 1 y' + p 0 y = 0`, where `y⁽ʲ⁾` is the `j`-th formal derivative of `y`.

Source: introduced here, for the differential equations (2) of R. P. Stanley, "Differentiably
finite power series", Europ. J. Combin. 1 (1980) 175–188, Theorem 1.2 (iii) (p. 176), which are
stated there for power series over `ℂ`. -/
def IsDFiniteOfOrder (y : K⟦X⟧) (r : ℕ) : Prop :=
  ∃ p : ℕ → K[X], p r ≠ 0 ∧ ∑ j ∈ Finset.range (r + 1), (p j : K⟦X⟧) * (⇑d⁄dX)^[j] y = 0

/-- **D-finite power series.** For a field `K`, a power series `y` over `K` is D-finite if it is
D-finite of order at most `r` for some natural number `r`: some linear differential equation
`p r y⁽ʳ⁾ + ⋯ + p 0 y = 0` with polynomial coefficients over `K` and `p r ≠ 0` holds.

Source: introduced here, for the differentiably finite power series of R. P. Stanley,
"Differentiably finite power series", Europ. J. Combin. 1 (1980) 175–188, Definition 1.1 and
Theorem 1.2 (pp. 175–176), which are stated there for power series over `ℂ`. -/
def IsDFinite (y : K⟦X⟧) : Prop :=
  ∃ r, IsDFiniteOfOrder y r

/-- **Equations of higher order.** For a field `K`, a power series `y` over `K` and natural numbers
`e ≤ r`, if `y` is D-finite of order at most `e`, then it is D-finite of order at most `r`:
differentiating an equation `p e y⁽ᵉ⁾ + ⋯ + p 0 y = 0` with `p e ≠ 0` gives an equation of order
`e + 1` whose leading coefficient is again `p e`.

Source: derived here, by differentiating the equation as in the proof of Theorem 1.2,
(iii) ⇒ (i), of R. P. Stanley, "Differentiably finite power series", Europ. J. Combin. 1 (1980)
175–188 (p. 176). -/
theorem isDFiniteOfOrder_of_le {y : K⟦X⟧} {e r : ℕ} (hy : IsDFiniteOfOrder y e) (her : e ≤ r) :
    IsDFiniteOfOrder y r := by
  induction r, her using Nat.le_induction with
  | base => exact hy
  | succ n _ ih =>
    obtain ⟨p, hpn, h⟩ := ih
    refine ⟨fun j => (if j ≤ n then Polynomial.derivative (p j) else 0) +
      (if j = 0 then 0 else p (j - 1)), by simpa using hpn, ?_⟩
    have hD := congrArg (fun f => d⁄dX f) h
    simp only [map_sum, map_zero, Derivation.leibniz, derivative_coe, smul_eq_mul] at hD
    rw [← hD]
    have hA : ∑ j ∈ Finset.range (n + 1 + 1),
        (((if j ≤ n then Polynomial.derivative (p j) else 0 : K[X])) : K⟦X⟧) * (⇑d⁄dX)^[j] y =
        ∑ j ∈ Finset.range (n + 1), ((Polynomial.derivative (p j) : K[X]) : K⟦X⟧) *
          (⇑d⁄dX)^[j] y := by
      rw [Finset.sum_range_succ]
      simp only [show ¬n + 1 ≤ n by omega, ↓reduceIte, Polynomial.coe_zero, zero_mul, add_zero]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjn : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      simp [hjn]
    have hB : ∑ j ∈ Finset.range (n + 1 + 1),
        (((if j = 0 then 0 else p (j - 1) : K[X])) : K⟦X⟧) * (⇑d⁄dX)^[j] y =
        ∑ j ∈ Finset.range (n + 1), ((p j : K[X]) : K⟦X⟧) * (⇑d⁄dX)^[j + 1] y := by
      rw [Finset.sum_range_succ']
      simp
    simp only [Polynomial.coe_add, add_mul, Finset.sum_add_distrib (M := K⟦X⟧)]
    rw [hA, hB, ← Finset.sum_add_distrib (M := K⟦X⟧), ← Finset.sum_add_distrib (M := K⟦X⟧)]
    apply Finset.sum_congr rfl
    intro j _
    rw [Function.iterate_succ_apply']
    ring

-- The `K[X]`-span of the first `r` derivatives, inside the power series.
private noncomputable abbrev lowSpan (y : K⟦X⟧) (r : ℕ) : Submodule K[X] K⟦X⟧ :=
  Submodule.span K[X] (Set.range fun j : Fin r => (⇑d⁄dX)^[j] y)

private theorem smul_eq_coe_mul (q : K[X]) (f : K⟦X⟧) : q • f = (q : K⟦X⟧) * f := by
  rw [Algebra.smul_def]
  rfl

-- The derivative of a polynomial multiple.
private theorem derivative_polySMul (q : K[X]) (f : K⟦X⟧) :
    d⁄dX (q • f) = (Polynomial.derivative q) • f + q • d⁄dX f := by
  rw [smul_eq_coe_mul, smul_eq_coe_mul, smul_eq_coe_mul, Derivation.leibniz, derivative_coe,
    smul_eq_mul, smul_eq_mul]
  ring

private theorem mul_derivative_pow (q : K[X]) (k : ℕ) :
    q * Polynomial.derivative (q ^ k) =
      (Polynomial.C (k : K) * Polynomial.derivative q) * q ^ k := by
  rcases k with _ | k
  · simp
  · rw [Polynomial.derivative_pow, Nat.add_sub_cancel]
    ring

-- If `y` satisfies an equation of order `r` with leading coefficient `q`, every derivative of `y`
-- has a multiple by a power of `q` in the `K[X]`-span of `y, …, y⁽ʳ⁻¹⁾`.
private theorem exists_pow_smul_mem_lowSpan {y : K⟦X⟧} {r : ℕ} {p : ℕ → K[X]}
    (h : ∑ j ∈ Finset.range (r + 1), (p j : K⟦X⟧) * (⇑d⁄dX)^[j] y = 0) (m : ℕ) :
    ∃ k : ℕ, p r ^ k • (⇑d⁄dX)^[m] y ∈ lowSpan y r := by
  set M := lowSpan y r with hM
  have hgen : ∀ j < r, (⇑d⁄dX)^[j] y ∈ M := fun j hj =>
    Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩
  -- The equation expresses `p r • y⁽ʳ⁾` through the lower derivatives.
  have htop : p r • (⇑d⁄dX)^[r] y ∈ M := by
    rw [Finset.sum_range_succ, add_eq_zero_iff_eq_neg] at h
    rw [smul_eq_coe_mul, ← neg_neg ((p r : K⟦X⟧) * _), ← h]
    refine M.neg_mem (M.sum_mem fun j hj => ?_)
    rw [← smul_eq_coe_mul]
    exact M.smul_mem _ (hgen j (Finset.mem_range.1 hj))
  -- Multiplication by `p r` after differentiation maps `M` into itself.
  have hD : ∀ v ∈ M, p r • d⁄dX v ∈ M := by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      have hsucc : d⁄dX ((⇑d⁄dX)^[(j : ℕ)] y) = (⇑d⁄dX)^[(j : ℕ) + 1] y :=
        (Function.iterate_succ_apply' _ _ _).symm
      rw [hsucc]
      rcases Nat.lt_or_ge ((j : ℕ) + 1) r with hj | hj
      · exact M.smul_mem _ (hgen _ hj)
      · rw [show (j : ℕ) + 1 = r by omega]
        exact htop
    | zero => simp
    | add x z _ _ hx hz =>
      rw [map_add, smul_add]
      exact M.add_mem hx hz
    | smul a x hxm hx =>
      rw [derivative_polySMul, smul_add, smul_smul, smul_comm]
      exact M.add_mem (M.smul_mem _ hxm) (M.smul_mem _ hx)
  induction m with
  | zero =>
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      exact ⟨1, by simpa using htop⟩
    · exact ⟨0, by simpa using hgen 0 hr⟩
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    refine ⟨k + 1, ?_⟩
    have h1 := hD _ hk
    rw [derivative_polySMul, smul_add, smul_smul, smul_smul, mul_derivative_pow, ← smul_smul,
      ← pow_succ'] at h1
    have h2 : (Polynomial.C (k : K) * Polynomial.derivative (p r)) •
        (p r ^ k • (⇑d⁄dX)^[m] y) ∈ M :=
      M.smul_mem _ hk
    have h3 := M.sub_mem h1 h2
    rw [add_sub_cancel_left] at h3
    rwa [Function.iterate_succ_apply']

-- A polynomial multiple of a power series, in the Laurent series.
private theorem coe_polySMul (q : K[X]) (f : K⟦X⟧) :
    ((q • f : K⟦X⟧) : K⸨X⸩) = algebraMap K[X] (RatFunc K) q • (f : K⸨X⸩) := by
  rw [smul_eq_coe_mul, Algebra.smul_def, map_mul]
  congr 1
  exact RatFunc.coe_coe q

-- The `K[X]`-span of the first `r` derivatives lies in their `K(x)`-span in the Laurent series.
private theorem mem_span_of_mem_lowSpan {y : K⟦X⟧} {r : ℕ} {v : K⟦X⟧} (hv : v ∈ lowSpan y r) :
    (v : K⸨X⸩) ∈ Submodule.span (RatFunc K)
      (Set.range fun j : Fin r => (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩)) := by
  induction hv using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨j, rfl⟩ := hx
    exact Submodule.subset_span ⟨j, rfl⟩
  | zero => simp
  | add x z _ _ hx hz =>
    rw [map_add]
    exact Submodule.add_mem _ hx hz
  | smul a x _ hx =>
    rw [coe_polySMul]
    exact Submodule.smul_mem _ _ hx

-- An equation of order `r` puts every derivative in the `K(x)`-span of `y, …, y⁽ʳ⁻¹⁾`.
private theorem mem_span_of_isDFiniteOfOrder {y : K⟦X⟧} {r : ℕ} (hy : IsDFiniteOfOrder y r)
    (m : ℕ) : (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩) ∈ Submodule.span (RatFunc K)
      (Set.range fun j : Fin r => (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩)) := by
  obtain ⟨p, hpr, h⟩ := hy
  obtain ⟨k, hk⟩ := exists_pow_smul_mem_lowSpan h m
  have h1 := mem_span_of_mem_lowSpan hk
  rw [coe_polySMul] at h1
  have hne : algebraMap K[X] (RatFunc K) (p r ^ k) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact pow_ne_zero _ hpr
  exact (Submodule.smul_mem_iff _ hne).1 h1

-- An equation of order `r` makes the derivative span finite-dimensional, of dimension at most `r`.
private theorem finiteDimensional_and_finrank_le {y : K⟦X⟧} {r : ℕ} (hy : IsDFiniteOfOrder y r) :
    FiniteDimensional (RatFunc K) (Submodule.span (RatFunc K)
        (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩))) ∧
      Module.finrank (RatFunc K) (Submodule.span (RatFunc K)
        (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩))) ≤ r := by
  have hle : Submodule.span (RatFunc K) (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩))
      ≤ Submodule.span (RatFunc K) (Set.range fun j : Fin r => (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩)) :=
    Submodule.span_le.2 (Set.range_subset_iff.2 fun m => mem_span_of_isDFiniteOfOrder hy m)
  have : FiniteDimensional (RatFunc K) (Submodule.span (RatFunc K)
      (Set.range fun j : Fin r => (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩))) :=
    FiniteDimensional.span_of_finite _ (Set.finite_range _)
  refine ⟨Submodule.finiteDimensional_of_le hle, ?_⟩
  calc _ ≤ Module.finrank (RatFunc K) (Submodule.span (RatFunc K)
          (Set.range fun j : Fin r => (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩))) :=
        Submodule.finrank_mono hle
    _ ≤ Fintype.card (Fin r) := finrank_range_le_card _
    _ = r := Fintype.card_fin r

-- A relation with polynomial coefficients, not all zero, gives an equation of order at most `n`.
private theorem exists_le_isDFiniteOfOrder {y : K⟦X⟧} :
    ∀ (n : ℕ) (c : ℕ → K[X]), (∃ i ≤ n, c i ≠ 0) →
      ∑ j ∈ Finset.range (n + 1), (c j : K⟦X⟧) * (⇑d⁄dX)^[j] y = 0 →
        ∃ e ≤ n, IsDFiniteOfOrder y e
  | 0, c, ⟨i, hi, hci⟩, h => by
    obtain rfl : i = 0 := by omega
    exact ⟨0, le_rfl, c, hci, h⟩
  | n + 1, c, ⟨i, hi, hci⟩, h => by
    by_cases hcn : c (n + 1) = 0
    · rw [Finset.sum_range_succ, hcn, Polynomial.coe_zero, zero_mul, add_zero] at h
      have hi' : i ≤ n := by
        rcases Nat.lt_or_ge i (n + 1) with hlt | hge
        · omega
        · exact absurd (show i = n + 1 by omega ▸ hci) (by simpa using hcn)
      obtain ⟨e, he, hy⟩ := exists_le_isDFiniteOfOrder n c ⟨i, hi', hci⟩ h
      exact ⟨e, by omega, hy⟩
    · exact ⟨n + 1, le_rfl, c, hcn, h⟩

/-- **D-finite power series and nonzero operators.** For a field `K`, a power series `y` over `K`
is D-finite if and only if there are a natural number `n` and polynomials `c 0, …, c n` over `K`,
not all zero, such that `c n y⁽ⁿ⁾ + ⋯ + c 1 y' + c 0 y = 0`: some nonzero linear differential
operator with polynomial coefficients annihilates `y`.

Source's version: Stanley states, for power series over `ℂ`, that D-finiteness is equivalent to
such an equation (Theorem 1.2, (i) ⇔ (iii)); his proof of (iii) ⇒ (i) starts from an equation
whose leading coefficient is nonzero.

Source: R. P. Stanley, "Differentiably finite power series", Europ. J. Combin. 1 (1980) 175–188,
Theorem 1.2 (iii) (p. 176), for equations whose polynomial coefficients are not all zero; derived
here: their equivalence with an equation whose leading coefficient is nonzero, the definition of
`IsDFinite`. -/
theorem isDFinite_iff_exists_sum_eq_zero (y : K⟦X⟧) :
    IsDFinite y ↔ ∃ (n : ℕ) (c : ℕ → K[X]), (∃ i ≤ n, c i ≠ 0) ∧
      ∑ j ∈ Finset.range (n + 1), (c j : K⟦X⟧) * (⇑d⁄dX)^[j] y = 0 := by
  constructor
  · rintro ⟨r, p, hpr, h⟩
    exact ⟨r, p, ⟨r, le_rfl, hpr⟩, h⟩
  · rintro ⟨n, c, hc, h⟩
    obtain ⟨e, -, he⟩ := exists_le_isDFiniteOfOrder n c hc h
    exact ⟨e, he⟩

-- A linear relation over `K(x)` among `y, …, y⁽ⁿ⁻¹⁾` gives an equation of order less than `n`.
private theorem exists_lt_isDFiniteOfOrder_of_not_linearIndependent {y : K⟦X⟧} {n : ℕ}
    (h : ¬LinearIndependent (RatFunc K) fun j : Fin n => (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩)) :
    ∃ e < n, IsDFiniteOfOrder y e := by
  obtain ⟨g, hg, i, hgi⟩ := Fintype.not_linearIndependent_iff.1 h
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors K[X]) Finset.univ g
  choose c hc using fun j : Fin n => hb j (Finset.mem_univ j)
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.isLt; omega⟩
  set c' : ℕ → K[X] := fun j => if hj : j < m + 1 then c ⟨j, hj⟩ else 0 with hc'
  have hbne : algebraMap K[X] (RatFunc K) (b : K[X]) ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))]
    exact nonZeroDivisors.coe_ne_zero b
  have hci : c i ≠ 0 := by
    intro h0
    have := hc i
    rw [h0, map_zero, Algebra.smul_def, eq_comm, mul_eq_zero] at this
    exact this.elim hbne hgi
  have hsum : ∑ j ∈ Finset.range (m + 1), (c' j : K⟦X⟧) * (⇑d⁄dX)^[j] y = 0 := by
    apply HahnSeries.ofPowerSeries_injective (Γ := ℤ)
    rw [map_sum, map_zero, ← Fin.sum_univ_eq_sum_range
      (fun j => HahnSeries.ofPowerSeries ℤ K ((c' j : K⟦X⟧) * (⇑d⁄dX)^[j] y))]
    calc ∑ j : Fin (m + 1), HahnSeries.ofPowerSeries ℤ K ((c' j : K⟦X⟧) * (⇑d⁄dX)^[j] y)
        = ∑ j : Fin (m + 1), (b : K[X]) • (g j • (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩)) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hcj : c' j = c j := by simp only [hc', j.isLt, ↓reduceDIte, Fin.eta]
          rw [hcj, ← smul_eq_coe_mul, coe_polySMul, hc j, ← smul_assoc]
      _ = (b : K[X]) • ∑ j : Fin (m + 1), g j • (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩) :=
          (Finset.smul_sum ..).symm
      _ = 0 := by rw [hg, smul_zero]
  have hci' : c' i ≠ 0 := by simpa only [hc', i.isLt, ↓reduceDIte, Fin.eta] using hci
  obtain ⟨e, he, hy⟩ := exists_le_isDFiniteOfOrder m c' ⟨i, by omega, hci'⟩ hsum
  exact ⟨e, by omega, hy⟩

-- A finite-dimensional derivative span gives an equation of order at most its dimension.
private theorem exists_le_finrank_isDFiniteOfOrder {y : K⟦X⟧}
    (hV : FiniteDimensional (RatFunc K) (Submodule.span (RatFunc K)
      (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩)))) :
    ∃ e ≤ Module.finrank (RatFunc K) (Submodule.span (RatFunc K)
      (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩))), IsDFiniteOfOrder y e := by
  set V := Submodule.span (RatFunc K) (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩))
  have hli : ¬LinearIndependent (RatFunc K)
      fun j : Fin (Module.finrank (RatFunc K) V + 1) => (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩) := by
    intro hli
    have h1 := finrank_span_eq_card hli
    have hle : Submodule.span (RatFunc K) (Set.range fun j : Fin (Module.finrank (RatFunc K) V + 1)
        => (((⇑d⁄dX)^[j] y : K⟦X⟧) : K⸨X⸩)) ≤ V :=
      Submodule.span_mono (Set.range_subset_iff.2 fun j => ⟨j, rfl⟩)
    have h2 := Submodule.finrank_mono hle
    rw [h1, Fintype.card_fin] at h2
    omega
  obtain ⟨e, he, hy⟩ := exists_lt_isDFiniteOfOrder_of_not_linearIndependent hli
  exact ⟨e, by omega, hy⟩

/-- **D-finiteness through the span of the derivatives.** For a field `K`, a power series `y` over
`K` is D-finite if and only if the `K(x)`-subspace of the field `K((x))` of Laurent series spanned
by `y` and its formal derivatives `y⁽ᵐ⁾`, `m ≥ 1`, is finite-dimensional. Here `K((x))` is a
vector space over the field `K(x)` of rational functions through the embedding of `K(x)` in
`K((x))`.

Source's version: Stanley states this for power series over `ℂ`, noting that virtually all of his
paper holds over any field of characteristic zero (p. 175).

Source: R. P. Stanley, "Differentiably finite power series", Europ. J. Combin. 1 (1980) 175–188,
Theorem 1.2, (i) ⇔ (iii) (pp. 175–176), with Definition 1.1 (p. 175). -/
theorem isDFinite_iff_finiteDimensional (y : K⟦X⟧) :
    IsDFinite y ↔ FiniteDimensional (RatFunc K) (Submodule.span (RatFunc K)
      (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩))) := by
  constructor
  · rintro ⟨r, hr⟩
    exact (finiteDimensional_and_finrank_le hr).1
  · intro hV
    obtain ⟨e, -, he⟩ := exists_le_finrank_isDFiniteOfOrder hV
    exact ⟨e, he⟩

/-- **The dimension of the derivative span is the least order.** For a field `K` and a D-finite
power series `y` over `K`, the dimension over `K(x)` of the subspace of `K((x))` spanned by `y`
and its formal derivatives is the least `r` such that `y` is D-finite of order at most `r`: the
least order `r` of a linear differential operator `p r D^r + ⋯ + p 1 D + p 0`, with polynomial
coefficients over `K` and `p r ≠ 0`, that annihilates `y`.

Source: derived here, following the proof of Theorem 1.2 of R. P. Stanley, "Differentiably
finite power series", Europ. J. Combin. 1 (1980) 175–188, (i) ⇒ (ii) and (iii) ⇒ (i) (p. 176). -/
theorem isLeast_finrank_span_iterate_derivative {y : K⟦X⟧} (hy : IsDFinite y) :
    IsLeast {r | IsDFiniteOfOrder y r} (Module.finrank (RatFunc K) (Submodule.span (RatFunc K)
      (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩)))) := by
  obtain ⟨r, hr⟩ := hy
  obtain ⟨e, he, hye⟩ := exists_le_finrank_isDFiniteOfOrder (finiteDimensional_and_finrank_le hr).1
  have hlow : ∀ s ∈ {r | IsDFiniteOfOrder y r}, Module.finrank (RatFunc K)
      (Submodule.span (RatFunc K) (Set.range fun m : ℕ => (((⇑d⁄dX)^[m] y : K⟦X⟧) : K⸨X⸩))) ≤ s :=
    fun s hs => (finiteDimensional_and_finrank_le hs).2
  obtain rfl := le_antisymm he (hlow e hye)
  exact ⟨hye, hlow⟩

/-- **In prime characteristic every power series is D-finite.** For a prime number `p`, a field
`K` of characteristic `p` and a power series `y` over `K`, `y` is D-finite of order at most `p`:
its `p`-th formal derivative vanishes.

Source: derived here. -/
theorem isDFiniteOfOrder_of_charP (p : ℕ) [hp : Fact p.Prime] [CharP K p] (y : K⟦X⟧) :
    IsDFiniteOfOrder y p := by
  have hD : (⇑d⁄dX)^[p] y = 0 := by
    ext k
    rw [coeff_iterate_derivative, map_zero]
    have hdvd : p ∣ (k + 1).ascFactorial p :=
      (Nat.dvd_factorial hp.out.pos le_rfl).trans (Nat.factorial_dvd_ascFactorial _ _)
    rw [(CharP.cast_eq_zero_iff K p _).2 hdvd, zero_mul]
  refine ⟨fun j => if j = p then 1 else 0, by simp, ?_⟩
  rw [Finset.sum_eq_single p]
  · simp [hD]
  · intro j _ hj
    simp [hj]
  · intro h
    exact absurd (Finset.self_mem_range_succ p) h

end PowerSeries
