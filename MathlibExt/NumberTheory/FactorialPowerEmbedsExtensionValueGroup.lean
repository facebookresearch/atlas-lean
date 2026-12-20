/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Valuation.Basic
public import Mathlib.FieldTheory.Minpoly.Finite
import Mathlib.Tactic

/-!
# A factorial embedding of value groups

Two terms of the minimal polynomial of a nonzero element share a nonzero valuation.
Their exponent gap is positive and at most the field degree, so it divides the factorial of
that degree.
Raising each upper value to this single universal power therefore puts it in the lower
value group without collapsing it or changing the order.
-/

namespace MathlibExt.NumberTheory
open Polynomial Finset

private lemma gap_mem {G : Type*} [CommGroup G] (H : Subgroup G) {x a b : G} (ha : a ∈ H)
    (hb : b ∈ H) {i j n : ℕ} (hi : i ≤ n) (hj : j ≤ n) (hne : i ≠ j)
    (h : a * x ^ i = b * x ^ j) : x ^ n.factorial ∈ H := by
  wlog lt : j < i generalizing i j a b
  · exact this hb ha hj hi hne.symm h.symm (by omega)
  have eq : x^(i-j) = a⁻¹*b := by
    have z : a*x^(i-j)*x^j = b*x^j := by rw [mul_assoc, ← pow_add,Nat.sub_add_cancel lt.le,h]
    exact eq_inv_mul_iff_mul_eq.mpr (mul_right_cancel z)
  obtain ⟨k,hk⟩ := Nat.dvd_factorial (by omega : 0 < i-j) (by omega : i-j ≤ n)
  rw [hk,pow_mul,eq]; exact H.pow_mem (H.mul_mem (H.inv_mem ha) hb) k

/-- **The factorial power embeds a finite extension's value group into the lower value group.**
Let $L/K$ be a finite extension of degree $n$ and $v$ a valuation on $L$. Then
$g \mapsto g^{n!}$ is a strictly increasing group homomorphism from $v(L^\times)$ to
$v(K^\times)$, where $v(K^\times)$ is the image of $K^\times$ under the restriction of $v$
to $K$. The groups here are the images on field units, not the entire codomain of the valuation.

Source: Pete L. Clark, *Algebraic Number Theory II: Valuations, Local Fields and Adeles*,
Lemma 1.59 and its proof, pp. 47–48 (not read; unverified). -/
public theorem factorial_power_embeds_extension_value_group (K L Γ : Type*)
    [Field K] [Field L] [Algebra K L] [FiniteDimensional K L] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation L Γ) :
    let upper := Units.map v.toMonoidHom
    let lower := upper.comp (Units.map (algebraMap K L).toMonoidHom)
    ∃ e : upper.range →* lower.range, StrictMono e ∧
      ∀ x, (e x).val = x.val ^ (Module.finrank K L).factorial := by
  classical
  intro U D
  let n := Module.finrank K L
  have lands (z : U.range) : z.val^n.factorial ∈ D.range := by
    obtain ⟨x,hx⟩ := z.property
    let f := minpoly K (x:L)
    let T (i : ℕ) := algebraMap K L (f.coeff i) * (x:L)^i
    let s := range (f.natDegree+1)
    have mem : f.natDegree ∈ s := mem_range.mpr (Nat.lt_succ_self _)
    have cf : f.coeff f.natDegree = 1 :=
      (minpoly.monic (Algebra.IsIntegral.isIntegral (x:L))).coeff_natDegree
    have top : v (T f.natDegree) ≠ 0 := by simp [T,cf,x.ne_zero]
    have sum : v (∑ i ∈ s,T i) = 0 := by
      change v (∑ i ∈ range (f.natDegree+1), algebraMap K L _ * (x:L)^i)=0
      simp only [← Algebra.smul_def]; rw [← aeval_eq_sum_range]; simp [f]
    obtain ⟨i,hi,j,hj,ne,ci,cj,eq⟩ := v.exists_map_eq_of_map_sum_eq_zero mem top sum
    have units (k : ℕ) (h : v (T k) ≠ 0) : f.coeff k ≠ 0 := fun bad ↦ h (by simp [T,bad])
    let a := Units.mk0 (f.coeff i) (units i ci); let b := Units.mk0 (f.coeff j) (units j cj)
    have vw : D a * U x ^ i = D b * U x ^ j := by
      apply Units.ext
      change v (algebraMap K L (f.coeff i))*v (x:L)^i = v (algebraMap K L (f.coeff j))*v (x:L)^j
      simpa only [T,map_mul,map_pow] using eq
    rw [← hx]
    apply gap_mem D.range (show D a ∈ D.range from ⟨a,rfl⟩)
      (show D b ∈ D.range from ⟨b,rfl⟩) _ _ ne vw
    · exact (Nat.le_of_lt_succ (mem_range.mp hi)).trans (minpoly.natDegree_le (A := K) (x:L))
    · exact (Nat.le_of_lt_succ (mem_range.mp hj)).trans (minpoly.natDegree_le (A := K) (x:L))
  let e : U.range →* D.range := {
    toFun := fun x ↦ ⟨x.val ^ n.factorial,lands x⟩
    map_one' := Subtype.ext (one_pow _)
    map_mul' := fun x y ↦ Subtype.ext (mul_pow x.val y.val _) }
  refine ⟨e,fun x y h ↦ ?_,fun _ ↦ rfl⟩
  change (x.val.val : Γ)^n.factorial < (y.val.val : Γ)^n.factorial
  exact pow_lt_pow_left₀ (show (x.val.val : Γ) < y.val.val from h) zero_le (Nat.factorial_ne_zero n)

end MathlibExt.NumberTheory
