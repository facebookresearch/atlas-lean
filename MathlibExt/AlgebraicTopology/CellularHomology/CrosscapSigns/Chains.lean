/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.CellularHomology.CrosscapSigns.Polygon
public import MathlibExt.Algebra.Homology.CyclicModuleHomology
public import Mathlib.Algebra.Module.Pi
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# The integral cellular complex of the signed polygon
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex
namespace CellularHomology.CrosscapSigns
variable {g : ℕ} (e : Fin g → Bool)
abbrev edge (i : Fin g) : (Fin g → ℤ) := Pi.single i 1

abbrev negTotal (x : Fin g → ℤ) := ∑ i, if e i then x i else 0

def lower : (Fin g → ℤ) →ₗ[ℤ] ℤ := ∑ i : Fin g, (sgn e i - 1) • LinearMap.proj i

def upper : ℤ →ₗ[ℤ] (Fin g → ℤ) := LinearMap.toSpanSingleton ℤ _ (walk e (polygon g))

lemma lower_apply (x : Fin g → ℤ) : lower e x = -2 * negTotal e x := by
  simp only [lower, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
    zsmul_eq_mul, negTotal, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _; cases h : e i <;> simp [sgn, unitSign, h]

lemma lower_edge (i : Fin g) : lower e (edge i) = sgn e i - 1 := by
  simp [lower, edge, LinearMap.sum_apply, Pi.single_apply, mul_ite]

lemma upper_apply (z : ℤ) (i : Fin g) : upper e z i = if e i then 0 else 2*z := by
  change z * walk e (polygon g) i = _; rw [polygon_read]
  cases h : e i <;> simp [sgn, unitSign, h]; ring

private lemma boundary_boundary (z : ℤ) : lower e (upper e z) = 0 := by
  rw [lower_apply]; suffices negTotal e (upper e z) = 0 by rw [this, mul_zero]
  apply Finset.sum_eq_zero; intro i _; cases h : e i <;> simp [upper_apply, h]

abbrev term (g : ℕ) : ℕ → ModuleCat.{0} ℤ
  | 0 | 2 => ModuleCat.of ℤ ℤ
  | 1 => ModuleCat.of ℤ (Fin g → ℤ)
  | _ + 3 => ModuleCat.of ℤ PUnit

abbrev differential : (n : ℕ) → term g (n+1) ⟶ term g n
  | 0 => ModuleCat.ofHom (lower e)
  | 1 => ModuleCat.ofHom (upper e)
  | _ + 2 => 0

abbrev complex := ChainComplex.of (term g) (differential e) (by
  rintro (_ | _ | i)
  · apply ModuleCat.hom_ext; exact LinearMap.ext (boundary_boundary e)
  · exact Limits.zero_comp
  · exact Limits.zero_comp)

lemma d_succ (j : ℕ) : (complex e).d (j + 1) j = differential e j := ChainComplex.of_d ..

/-- **Cellular boundary maps for every integral sign character of the crosscap surface.**
The vertex, edge and polygon chain groups are $\mathbb Z$, $\mathbb Z^g$ and $\mathbb Z$.
The boundary of edge $i$ is $(\epsilon_i-1)$ times the vertex; the coordinate of the polygon
boundary on edge $i$ is $1+\epsilon_i$. All higher terms vanish.

Source: Derived here for the polygon model of the problem posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.H, Exercise 2, printed p. 336, for the orientation-system groups. Example 2.37, printed
p. 141, gives the polygon and the ordinary calculation; p. 333 discusses cellular local
coefficients in general. -/
theorem boundaries (i : Fin g) : (complex e).d 1 0 (edge i) = sgn e i - 1 ∧
    (complex e).d 2 1 (1 : ℤ) i = 1 + sgn e i := by
  rw [d_succ e 0, d_succ e 1]
  exact ⟨lower_edge e i, (one_mul _).trans (polygon_read e i)⟩

lemma higher (d : ℕ) : Limits.IsZero ((complex e).homology (d + 3)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ ((complex e).sc (d + 3))
    (ModuleCat.isZero_iff_subsingleton.mpr (inferInstanceAs (Subsingleton PUnit.{1})))

end CellularHomology.CrosscapSigns
