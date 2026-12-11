/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Monomials determine continuous linear functionals on an interval

Polynomial density gives two uniqueness results: one identifies integration among continuous
linear functionals, and one identifies the zero function by its moments.
-/

public section

open Set Polynomial MeasureTheory unitInterval

namespace ContinuousMap

/-- **Continuous linear maps on interval function spaces are determined by monomials.**
Let $a,b$ be real and $E$ a real normed space. Two continuous linear maps from
$C([a,b],\mathbb R)$ to $E$ are equal if they agree on $x\mapsto x^n$ for all integers $n\ge0$.
Here $[a,b]$ is empty if $b<a$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.5, p. 189, prescribes the moments of integration on the unit interval; uniqueness
for two maps with an arbitrary normed target and on arbitrary closed intervals is derived here. -/
theorem linearMap_eq_of_monomials {a b : ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : C(Icc a b, ℝ) →L[ℝ] E} (h : ∀ n : ℕ,
      F ⟨fun x => (x : ℝ)^n, by fun_prop⟩ = G ⟨fun x => (x : ℝ)^n, by fun_prop⟩) : F = G := by
  let A := toContinuousMapOnAlgHom (Icc a b)
  have hp (p : ℝ[X]) : F (A p) = G (A p) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, hp, hq]
    | monomial n r =>
      let m : C(Icc a b, ℝ) := ⟨fun x => (x : ℝ)^n, by fun_prop⟩
      have he : A ((monomial n) r) = r • m := by
        ext x
        change ((monomial n) r).eval (x : ℝ) = r * (x : ℝ)^n
        simp
      rw [he, map_smul, map_smul, show F m = G m from h n]
  apply ContinuousLinearMap.ext
  intro f
  have hc : f ∈ closure (Set.range A) := by
    have hm := continuousMap_mem_polynomialFunctions_closure a b f
    rwa [← SetLike.mem_coe, Subalgebra.topologicalClosure_coe, polynomialFunctions_coe] at hm
  exact closure_minimal (s := Set.range A) (fun _ ⟨p, he⟩ => he ▸ hp p)
    (isClosed_eq F.continuous G.continuous) hc

private noncomputable def intMap : C(I, ℝ) →L[ℝ] ℝ :=
  L1.integralCLM.comp (ContinuousMap.toLp 1 volume ℝ)

private theorem intMap_apply (f : C(I, ℝ)) : intMap f = ∫ x : I, f x := by
  simp only [intMap, ContinuousLinearMap.comp_apply]
  rw [← L1.integral_eq, L1.integral_eq_integral]
  exact integral_congr_ae (ContinuousMap.coeFn_toLp (p := 1) (𝕜 := ℝ) volume f)

private theorem integral_on_unit (g : ℝ → ℝ) : (∫ x : I, g ↑x) = ∫ x in (0 : ℝ)..1, g x := by
  rw [integral_subtype measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le zero_le_one]

/-- **Monomial values characterize integration on the unit interval.**
Suppose $F:C([0,1],\mathbb R)\to\mathbb R$ is continuous and linear. If $F(x\mapsto x^n)=1/(n+1)$
for every integer $n\ge0$, then $F(f)=\int_0^1 f(x)\,dx$ for every continuous real $f$ on the
unit interval.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.5, p. 189. -/
theorem eq_integral_of_monomial_values (F : C(I, ℝ) →L[ℝ] ℝ)
    (h : ∀ n : ℕ, F ⟨fun x => (x : ℝ)^n, by fun_prop⟩ = 1 / ((n : ℝ) + 1)) (f : C(I, ℝ)) :
    F f = ∫ x : I, f x := by
  have he : F = intMap := by
    apply linearMap_eq_of_monomials
    intro n
    rw [h, intMap_apply]
    change _ = ∫ x : I, (x : ℝ)^n
    rw [integral_on_unit (fun t => t^n), integral_pow]
    simp
  rw [he, intMap_apply]

/-- **A continuous function with zero monomial moments on the unit interval vanishes.**
If $f:[0,1]\to\mathbb R$ is continuous and $\int_0^1 f(x)x^n\,dx=0$ for every integer $n\ge0$,
then $f(x)=0$ for every $x\in[0,1]$.

Source: Jiří Lebl, [*Basic Analysis II*](https://www.jirka.org/ra/realanal2.pdf), v6.3, §11.7,
Exercise 11.7.4, p. 189. -/
theorem eq_zero_of_monomial_integrals {f : ℝ → ℝ} (hc : ContinuousOn f (Icc 0 1))
    (h : ∀ n : ℕ, (∫ x in (0 : ℝ)..1, f x * x^n) = 0) : ∀ x ∈ Icc (0 : ℝ) 1, f x = 0 := by
  let g : C(I, ℝ) := ⟨fun x => f x, continuousOn_iff_continuous_domRestrict.mp hc⟩
  let F := intMap.comp (ContinuousLinearMap.mul ℝ C(I, ℝ) g)
  have he : F = 0 := by
    apply linearMap_eq_of_monomials
    intro n
    change intMap (g * ⟨fun x => (x : ℝ)^n, by fun_prop⟩) = 0
    rw [intMap_apply]
    exact (integral_on_unit (fun x => f x * x^n)).trans (h n)
  have hz : (∫ x in (0 : ℝ)..1, f x * f x) = 0 := by
    rw [← integral_on_unit, ← show intMap (g*g) = ∫ x : I, f ↑x * f ↑x from intMap_apply _]
    change F g = 0
    rw [he]; rfl
  intro x hx
  by_contra hn
  have hp := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (f := fun _ => (0 : ℝ)) zero_lt_one continuousOn_const (hc.mul hc)
    (fun y _ => mul_self_nonneg _) ⟨x, hx, mul_self_pos.mpr hn⟩
  simp [hz] at hp

end ContinuousMap
