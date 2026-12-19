/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Fourier.DiscreteSine
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-!
# The Fermi–Pasta–Ulam–Tsingou chain

## i. Overview

Unit masses interact across nearest-neighbor bonds, including both bonds to fixed walls. The
quadratic and cubic corrections to the spring force are independent real parameters. Sites
and modes use `Fin n`: index `i` represents site or mode `i + 1` in the usual notation.

## ii. Key results

`hamiltonian_hasDerivAt` identifies both Hamiltonian gradients by taking the derivative along
an arbitrary path. The normalized sine transformation preserves the canonical alternating
form, diagonalizes the harmonic Hamiltonian, and gives conserved energies in the harmonic case.

## iii. Table of contents

* Bond potential, Hamiltonian, equations of motion and energy conservation
* Fixed-end normal coordinates, frequencies and harmonic mode energies
* The single moving mass

## iv. References

* E. Fermi, J. Pasta and S. Ulam, *Studies of Nonlinear Problems. I*, LA-1940 (1955),
  pp. 3–6, especially Eqs. (1), (2), (4) and (5b). Computations by Mary Tsingou.
* T. Dauxois, M. Peyrard and S. Ruffo, *The Fermi–Pasta–Ulam “numerical experiment”:
  history and pedagogical perspectives*, arXiv:nlin/0501053v2, §1, Eqs. (1)–(2) and Fig. 1.
-/

@[expose] public section

noncomputable section

open DiscreteSine Matrix Real Set

namespace FPUT

/-- For real coefficients `α, β` and bond extension `r`, the unit-stiffness spring stores
`r²/2 + αr³/3 + βr⁴/4`; setting either coefficient to zero gives the other pure chain.
Sources: LA-1940, Eqs. (1)–(2), integrated and added here; arXiv:nlin/0501053v2, Eq. (1). -/
def potential (α β r : ℝ) : ℝ := r ^ 2 / 2 + α * r ^ 3 / 3 + β * r ^ 4 / 4

/-- For arbitrary real coefficients and extension, the spring tension is `r + αr² + βr³`.
Sources: LA-1940, p. 4, Eqs. (1)–(2), combining the two corrections. -/
def tension (α β r : ℝ) : ℝ := r + α * r ^ 2 + β * r ^ 3

/-- For every real `α, β, r`, the spring tension is the derivative of the potential at `r`.
Sources: derived here from LA-1940, Eqs. (1)–(2). -/
lemma hasDerivAt_potential (α β r : ℝ) : HasDerivAt (potential α β) (tension α β r) r := by
  have h := hasDerivAt_id r
  apply ((((h.pow 2).div_const 2).add (((h.pow 3).const_mul α).div_const 3)).add
    (((h.pow 4).const_mul β).div_const 4)).congr_deriv
  simp [tension]; ring

/-- The fixed-end Fermi–Pasta–Ulam–Tsingou Hamiltonian of `n` unit masses with unit linear
stiffness, real parameters `α, β`, displacements `q` and momenta `p` is the sum of `pᵢ²/2`
over moving masses and `V(qⱼ₊₁ − qⱼ)` over all `n + 1` bonds, with both wall displacements
zero and `V(r) = r²/2 + αr³/3 + βr⁴/4`. The empty sum convention extends it to `n = 0`.
Sources: arXiv:nlin/0501053v2, §1, Eq. (1); quartic term from LA-1940, Eq. (2). -/
def hamiltonian {n : ℕ} (α β : ℝ) (q p : Fin n → ℝ) : ℝ :=
  (∑ i, p i ^ 2 / 2) + ∑ j, potential α β (difference q j)

/-- For any real `α, β` and displacement vector `q` on `n` moving sites, the force at site
`i < n` is the tension in its right bond minus that in its left bond (zero wall displacements).
Sources: LA-1940, p. 4, Eqs. (1)–(2), combining the two corrections. -/
def force {n : ℕ} (α β : ℝ) (q : Fin n → ℝ) : Fin n → ℝ :=
  divergence (fun j ↦ tension α β (difference q j))

/-- A solution has at least one site and real paths `q, p` defined on all of `ℝ`. The equations
`q̇ᵢ = pᵢ` and `ṗᵢ = Fᵢ(q)` for the fixed-end force with real coefficients `α, β` are required
only at times `t ∈ I`. The derivatives are ordinary two-sided derivatives, not derivatives
within `I`: at a boundary point belonging to `I`, they depend on path values outside `I`.
Sources: LA-1940, p. 4, Eqs. (1)–(2); arXiv:nlin/0501053v2, Eq. (1). -/
def IsSolutionOn {n : ℕ} (α β : ℝ) (I : Set ℝ) (q p : ℝ → Fin n → ℝ) : Prop :=
  0 < n ∧ ∀ t ∈ I, (∀ i, HasDerivAt (fun s ↦ q s i) (p t i) t) ∧
    ∀ i, HasDerivAt (fun s ↦ p s i) (force α β (q t) i) t

/-- At each time of an open solution domain, the second derivative of site `i` equals
`V′(qᵢ₊₁ − qᵢ) − V′(qᵢ − qᵢ₋₁)` with fixed walls and arbitrary real `α, β`.
Sources: LA-1940, p. 4, Eqs. (1)–(2); the combined force is derived here. -/
theorem IsSolutionOn.acceleration {n : ℕ} {α β : ℝ} {I : Set ℝ} {q p : ℝ → Fin n → ℝ}
    (h : IsSolutionOn α β I q p) (ho : IsOpen I) {t : ℝ} (ht : t ∈ I) (i : Fin n) :
    deriv (deriv (fun s ↦ q s i)) t = force α β (q t) i := by
  apply HasDerivAt.deriv
  apply ((h.2 t ht).2 i).congr_of_eventuallyEq
  filter_upwards [ho.mem_nhds ht] with s hs using ((h.2 s hs).1 i).deriv

private lemma bond_derivative {n : ℕ} {q : ℝ → Fin n → ℝ} {u : Fin n → ℝ} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (u i) t) (j : Fin (n + 1)) :
    HasDerivAt (fun s ↦ difference (q s) j) (difference u j) t := by
  have hR : HasDerivAt (fun s ↦ Fin.snoc (α := fun _ ↦ ℝ) (q s) 0 j)
      (Fin.snoc (α := fun _ ↦ ℝ) u 0 j) t := by
    cases j using Fin.lastCases <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]
    · exact hasDerivAt_const _ _
    · exact hq _
  have hL : HasDerivAt (fun s ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (q s) j)
      (Fin.cons (α := fun _ ↦ ℝ) 0 u j) t := by
    cases j using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ]
    · exact hasDerivAt_const _ _
    · exact hq _
  exact hR.sub hL

/-- For any real coefficients and paths through the `n`-site phase space with coordinate
derivatives `u,v` at time `t`, the Hamiltonian has derivative `p·v − u·F(q)` there.
In particular the momentum gradient is `p` and the displacement gradient is `−F(q)`.
Sources: derived here from arXiv:nlin/0501053v2, Eq. (1), and LA-1940, Eqs. (1)–(2). -/
theorem hamiltonian_hasDerivAt {n : ℕ} (α β : ℝ) {q p : ℝ → Fin n → ℝ} {u v : Fin n → ℝ}
    {t : ℝ} (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (u i) t)
    (hp : ∀ i, HasDerivAt (fun s ↦ p s i) (v i) t) :
    HasDerivAt (fun s ↦ hamiltonian α β (q s) (p s))
      ((p t ⬝ᵥ v) - (u ⬝ᵥ force α β (q t))) t := by
  have hk (i : Fin n) : HasDerivAt (fun s ↦ p s i ^ 2 / 2) (p t i * v i) t := by
    exact (((hp i).pow 2).div_const 2).congr_deriv (by norm_num; ring)
  have hv (j : Fin (n + 1)) := (hasDerivAt_potential α β (difference (q t) j)).comp t
    (bond_derivative hq j)
  apply ((HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hk i)).add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ ↦ hv j))).congr_deriv
  rw [dotProduct, dotProduct, force, sum_mul_divergence]
  simp [mul_comm]

/-- Along any fixed-end chain solution on an open connected set of times, the Hamiltonian
has the same value at any two times in that set, for arbitrary real `α, β`.
Sources: derived here from the Hamiltonian and equations in arXiv:nlin/0501053v2, §1. -/
theorem IsSolutionOn.hamiltonian_eq {n : ℕ} {α β : ℝ} {I : Set ℝ} {q p : ℝ → Fin n → ℝ}
    (h : IsSolutionOn α β I q p) (ho : IsOpen I) (hc : IsPreconnected I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) :
    hamiltonian α β (q s) (p s) = hamiltonian α β (q t) (p t) := by
  have hd (x : ℝ) (hx : x ∈ I) := hamiltonian_hasDerivAt α β (h.2 x hx).1 (h.2 x hx).2
  exact ho.is_const_of_deriv_eq_zero hc
    (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ by simpa using (hd x hx).deriv) hs ht

/-- For any real site vector `x`, its `k`th normal coordinate is the sum of `xᵢ` against
`√(2/(n+1)) sin((i+1)(k+1)π/(n+1))`, with `i,k < n` zero-based. Use `x=q` or `x=p`.
Sources: Dauxois, Peyrard and Ruffo, arXiv:nlin/0501053v2, §1, preceding Eq. (2). -/
def normal {n : ℕ} (x : Fin n → ℝ) : Fin n → ℝ := matrix n *ᵥ x

/-- The fixed-end angular frequency at zero-based mode `k < n` is `2 sin((k+1)π/(2(n+1)))`,
with unit mass and unit stiffness.
Sources: Dauxois, Peyrard and Ruffo, arXiv:nlin/0501053v2, §1, preceding Eq. (2). -/
def frequency {n : ℕ} (k : Fin n) : ℝ := 2 * sin (((k.val : ℝ) + 1) * π / (n + 1) / 2)

/-- At any real displacement and momentum, harmonic mode energy for `k < n` is
`(Pₖ² + ωₖ² Qₖ²)/2`. This does not include anharmonic potential energy.
Sources: Dauxois, Peyrard and Ruffo, arXiv:nlin/0501053v2, §1, Eq. (2) and Fig. 1. -/
def modeEnergy {n : ℕ} (q p : Fin n → ℝ) (k : Fin n) : ℝ :=
  ((normal p k) ^ 2 + frequency k ^ 2 * (normal q k) ^ 2) / 2

/-- For any two real `n`-site vectors, the normal-coordinate transformation preserves
Euclidean dot products, including the empty dot product when `n = 0`.
Sources: derived here from arXiv:nlin/0501053v2, §1, Eq. (2). -/
theorem normal_dot_normal {n : ℕ} (x y : Fin n → ℝ) : normal x ⬝ᵥ normal y = x ⬝ᵥ y := by
  have h := Matrix.dotProduct_transpose_mulVec (matrix n) (normal x) y
  rw [transpose_matrix] at h
  simpa only [normal, Matrix.mulVec_mulVec, matrix_mul_self, Matrix.one_mulVec,
    dotProduct_comm y x] using h

/-- Applying normal coordinates to both coordinates and momenta preserves the canonical
symplectic form `q·v − p·u` on any two real phase vectors `(q,p)` and `(u,v)` of equal size.
Sources: derived here from the sine change of variables in arXiv:nlin/0501053v2, §1. -/
theorem normal_symplectic {n : ℕ} (q p u v : Fin n → ℝ) :
    normal q ⬝ᵥ normal v - normal p ⬝ᵥ normal u = q ⬝ᵥ v - p ⬝ᵥ u := by
  rw [normal_dot_normal, normal_dot_normal]

/-- For every real fixed-end displacement vector with zero nonlinear coefficients and each
mode `k < n`, the transformed force equals `−ωₖ² Qₖ`.
Sources: arXiv:nlin/0501053v2, §1, Eq. (2), diagonal harmonic term; derived here. -/
theorem normal_harmonic_force {n : ℕ} (q : Fin n → ℝ) (k : Fin n) :
    normal (force 0 0 q) k = -frequency k ^ 2 * normal q k := by
  change (∑ i, matrix n k i * divergence _ i) = _
  simp only [tension, zero_mul, add_zero]
  rw [sum_mul_divergence]
  have h := sum_mul_divergence q (difference (matrix n k))
  simp_rw [divergence_difference_matrix] at h
  change (∑ i, q i * (-frequency k ^ 2 * matrix n k i)) = _ at h
  simp_rw [mul_left_comm (q _) (-frequency k ^ 2), mul_comm (q _) (matrix n k _)] at h
  rw [← Finset.mul_sum] at h
  simpa only [normal, Matrix.mulVec_apply_eq_sum,
    mul_comm (difference (matrix n k) _) (difference q _)] using h.symm

/-- For all real `n`-site displacements and momenta, the sum of harmonic mode energies is
the quadratic part of the Hamiltonian: kinetic energy plus half the sum of squared extensions
of all `n + 1` bonds, including the two wall bonds for `n ≥ 1`.
Sources: arXiv:nlin/0501053v2, §1, Eq. (2), harmonic part; derived here. -/
theorem sum_modeEnergy {n : ℕ} (q p : Fin n → ℝ) : ∑ k, modeEnergy q p k = hamiltonian 0 0 q p := by
  have hk := normal_dot_normal p p
  have hv := normal_dot_normal q (force 0 0 q)
  simp only [dotProduct] at hv
  simp_rw [normal_harmonic_force] at hv
  simp only [force, tension, zero_mul, add_zero, sum_mul_divergence] at hv
  simp only [dotProduct, ← sq] at hk
  simp_rw [show ∀ k, normal q k * (-frequency k ^ 2 * normal q k) =
    -(frequency k ^ 2 * normal q k ^ 2) from fun k ↦ by ring] at hv
  simp only [Finset.sum_neg_distrib, neg_inj, ← sq] at hv
  simp only [modeEnergy, hamiltonian, potential, zero_mul, zero_div, add_zero,
    ← Finset.sum_div, Finset.sum_add_distrib, hk, hv, add_div]

private lemma normal_derivative {n : ℕ} {q : ℝ → Fin n → ℝ} {u : Fin n → ℝ} {t : ℝ}
    (hq : ∀ i, HasDerivAt (fun s ↦ q s i) (u i) t) (k : Fin n) :
    HasDerivAt (fun s ↦ normal (q s) k) (normal u k) t :=
  HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hq i).const_mul (matrix n k i)

/-- In the harmonic chain (`α = β = 0`), each individual mode energy agrees at any two times
of any open connected time set on which the fixed-end equations of motion hold.
Sources: LA-1940, pp. 5–6; arXiv:nlin/0501053v2, §1, Eq. (2), derived here. -/
theorem IsSolutionOn.modeEnergy_eq {n : ℕ} {I : Set ℝ} {q p : ℝ → Fin n → ℝ}
    (h : IsSolutionOn 0 0 I q p) (ho : IsOpen I) (hc : IsPreconnected I)
    {s t : ℝ} (hs : s ∈ I) (ht : t ∈ I) (k : Fin n) : modeEnergy (q s) (p s) k =
      modeEnergy (q t) (p t) k := by
  have hd (x : ℝ) (hx : x ∈ I) : HasDerivAt (fun y ↦ modeEnergy (q y) (p y) k) 0 x := by
    have hq := normal_derivative (h.2 x hx).1 k
    have hp := normal_derivative (h.2 x hx).2 k
    rw [normal_harmonic_force] at hp
    apply (((hp.pow 2).add ((hq.pow 2).const_mul (frequency k ^ 2))).div_const 2).congr_deriv
    norm_num; ring
  exact ho.is_const_of_deriv_eq_zero hc
    (fun x hx ↦ (hd x hx).differentiableAt.differentiableWithinAt)
    (fun x hx ↦ (hd x hx).deriv) hs ht

/-- For one moving mass and any real parameters the two opposite bonds cancel the cubic
potential, giving `p²/2 + q² + βq⁴/2` independently of `α`.
Sources: derived here from LA-1940, Eqs. (1)–(2), with the fixed ends of arXiv:nlin/0501053v2. -/
lemma hamiltonian_one (α β : ℝ) (q p : Fin 1 → ℝ) :
    hamiltonian α β q p = p 0 ^ 2 / 2 + q 0 ^ 2 + β * q 0 ^ 4 / 2 := by
  have h₀ : difference q 0 = q 0 := by
    change Fin.snoc (α := fun _ ↦ ℝ) q 0 (0 : Fin 1).castSucc -
      Fin.cons (α := fun _ ↦ ℝ) 0 q 0 = q 0
    simp
  have h₁ : difference q 1 = -q 0 := by
    change Fin.snoc (α := fun _ ↦ ℝ) q 0 (Fin.last 1) -
      Fin.cons (α := fun _ ↦ ℝ) 0 q (0 : Fin 1).succ = -q 0
    rw [Fin.snoc_last, Fin.cons_succ, zero_sub]
  unfold hamiltonian
  rw [Fin.sum_univ_one, Fin.sum_univ_two (fun j : Fin 2 ↦ potential α β (difference q j))]
  rw [h₀, h₁]
  unfold potential
  ring

/-- For one moving mass and arbitrary real `α, β`, the harmonic energy of the only mode is
`p²/2 + q²`, the full Hamiltonian minus `βq⁴/2`.
Sources: derived here from the harmonic energy in arXiv:nlin/0501053v2, Eq. (2), and the
opposite fixed-end bond extensions in LA-1940, Eqs. (1)–(2). -/
lemma modeEnergy_one (α β : ℝ) (q p : Fin 1 → ℝ) :
    modeEnergy q p 0 = p 0 ^ 2 / 2 + q 0 ^ 2 ∧
      modeEnergy q p 0 = hamiltonian α β q p - β * q 0 ^ 4 / 2 := by
  have h := sum_modeEnergy q p
  rw [Fin.sum_univ_one, hamiltonian_one] at h
  simp only [zero_mul, zero_div, add_zero] at h
  exact ⟨h, by rw [h, hamiltonian_one]; ring⟩

end FPUT
