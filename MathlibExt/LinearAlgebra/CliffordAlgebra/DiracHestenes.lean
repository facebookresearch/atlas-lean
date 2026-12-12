/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.CliffordAlgebra.Contraction
import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! # Dirac's equation in real even spacetime algebra -/

@[expose] public section
noncomputable section
namespace DiracHestenes

open Matrix CliffordAlgebra

private abbrev V := Fin 4 → ℝ
private abbrev S := Fin 4 → ℂ
private abbrev Mat := Matrix (Fin 4) (Fin 4) ℂ
private abbrev Q := QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)
private abbrev Cl := CliffordAlgebra Q
private abbrev b (i : Fin 4) : V := Pi.single i 1
private abbrev g (i : Fin 4) := ι Q (b i)
private abbrev raised (i : Fin 4) := if i = 0 then g i else -g i
private abbrev u : S := Pi.single 0 1
private abbrev J : even Q := ⟨g 2 * g 1, ι_mul_ι_mem_evenOdd_zero Q _ _⟩

private def gamma (v : V) : Mat :=
  let t : ℂ := v 0
  let x : ℂ := v 1
  let y : ℂ := v 2
  let z : ℂ := v 3
  !![t, 0, z, x - y * Complex.I; 0, t, x + y * Complex.I, -z;
     -z, -x + y * Complex.I, -t, 0; -x - y * Complex.I, z, 0, -t]

private def gammaL : V →ₗ[ℝ] Mat where
  toFun := gamma
  map_add' v w := by ext i j : 2; fin_cases i <;> fin_cases j <;> simp [gamma] <;> ring
  map_smul' a v := by
    ext i j : 2; fin_cases i <;> fin_cases j <;> simp [gamma, Algebra.smul_def] <;> ring

private lemma gamma_sq (v : V) : gamma v * gamma v = algebraMap ℝ Mat (Q v) := by
  rw [Matrix.algebraMap_eq_diagonal, QuadraticMap.weightedSumSquares_apply, Fin.sum_univ_four]
  ext i j : 2; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [gamma, Matrix.mul_apply, Fin.sum_univ_four] <;> ring

private def rep : Cl →ₐ[ℝ] Mat := CliffordAlgebra.lift Q ⟨gammaL, gamma_sq⟩
private lemma rep_vec (v : V) : rep (ι Q v) = gamma v := CliffordAlgebra.lift_ι_apply ..

private def column : Cl →ₗ[ℝ] S where
  toFun a := (rep a).col 0
  map_add' a z := by ext i; simp [Matrix.col]
  map_smul' c z := by ext i; simp [Matrix.col]

private lemma column_mul (a z : Cl) : column (a * z) = rep a *ᵥ column z := by
  change (rep (a * z)).col 0 = _; rw [map_mul, col_mul_eq_mulVec_col]; rfl

private lemma column_time : column (g 0) = u := by
  change (rep (ι Q _)).col 0 = _; rw [rep_vec]; funext i
  fin_cases i <;> norm_num [gamma, b, u, Matrix.col, Pi.single_apply]

private lemma column_J : column J = Complex.I • u := by
  change (rep (g 2 * g 1)).col 0 = _; rw [map_mul, rep_vec, rep_vec]
  funext i; fin_cases i <;>
    norm_num [gamma, b, u, Matrix.col, Matrix.mul_apply, Fin.sum_univ_four, Pi.single_apply]

private lemma column_mul_J (a : Cl) : column (a * J) = Complex.I • column a := by
  rw [column_mul, column_J, Matrix.mulVec_smul]; simp [u, column]

private lemma time_sq : g 0 * g 0 = 1 := by
  rw [ι_sq_scalar]; norm_num [Q, Fin.sum_univ_four, b, Pi.single_apply]

private lemma prod_mem {i j : ZMod 2} {a z : Cl} (ha : a ∈ evenOdd Q i) (hz : z ∈ evenOdd Q j) :
    a * z ∈ evenOdd Q (i + j) := SetLike.mul_mem_graded ha hz

private lemma eo {a z : Cl} (ha : a ∈ even Q) (hz : z ∈ evenOdd Q 1) : a * z ∈ evenOdd Q 1 := by
  simpa only [zero_add] using prod_mem (i := 0) ha hz

private lemma oe {a z : Cl} (ha : a ∈ evenOdd Q 1) (hz : z ∈ even Q) : a * z ∈ evenOdd Q 1 := by
  simpa only [add_zero] using prod_mem (j := 0) ha hz

private lemma oo {a z : Cl} (ha : a ∈ evenOdd Q 1) (hz : z ∈ evenOdd Q 1) : a * z ∈ even Q := by
  change a * z ∈ evenOdd Q 0
  simpa only [show (1 + 1 : ZMod 2) = 0 by decide] using prod_mem ha hz

-- Right multiplication by the timelike generator exchanges parity and is its own inverse.
private def paritySwap : even Q ≃ₗ[ℝ] evenOdd Q 1 where
  toFun a := ⟨a.val * g 0, eo a.property (ι_mem_evenOdd_one Q (b 0))⟩
  invFun a := ⟨a.val * g 0, oo a.property (ι_mem_evenOdd_one Q (b 0))⟩
  left_inv a := Subtype.ext (by dsimp; rw [mul_assoc, time_sq, mul_one])
  right_inv a := Subtype.ext (by dsimp; rw [mul_assoc, time_sq, mul_one])
  map_add' a z := Subtype.ext (add_mul ..)
  map_smul' c a := Subtype.ext (smul_mul_assoc ..)

private def ev := column.comp (even Q).val.toLinearMap

-- Four even monomials supply the real coordinate columns. Multiplying each on the right by
-- the spin bivector supplies its imaginary counterpart.
private lemma ev_surj : Function.Surjective ev := by
  let pair (i j : Fin 4) : even Q := ⟨g i * g j, ι_mul_ι_mem_evenOdd_zero Q (b i) (b j)⟩
  let w : Fin 4 → even Q := ![1, pair 3 1, pair 0 3, pair 0 1]
  have hw (i : Fin 4) : ev (w i) = Pi.single i 1 := by
    funext j; fin_cases i <;> fin_cases j <;>
      norm_num [ev, column, w, pair, g, rep_vec, gamma, b, col, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.one_apply, Pi.single_apply]
  intro z
  refine ⟨∑ i, ((z i).re • w i + (z i).im • (w i * J)), ?_⟩
  have hj (i : Fin 4) : ev (w i * J) = Complex.I • ev (w i) := column_mul_J _
  simp only [map_sum, map_add, map_smul, hw, hj]
  funext j; simp [Pi.single_apply, Finset.sum_apply, Complex.real_smul, Finset.sum_add_distrib]

private lemma ev_bij : Function.Bijective ev := by
  let bas := (Module.finBasis ℝ V).ExteriorAlgebra.map (CliffordAlgebra.equivExterior Q).symm
  let : FiniteDimensional ℝ Cl := Module.Finite.of_basis bas
  have hCl : Module.finrank ℝ Cl = 16 := by rw [Module.finrank_eq_card_basis bas]; simp [V]
  have hs := Submodule.finrank_add_eq_of_isCompl (evenOdd_isCompl Q)
  change Module.finrank ℝ (even Q) + Module.finrank ℝ (evenOdd Q 1) = _ at hs
  rw [← paritySwap.finrank_eq, hCl] at hs
  have he : Module.finrank ℝ (even Q) = Module.finrank ℝ S := by
    have hdim : Module.finrank ℝ S = 8 := by
      simp [S, Module.finrank_pi_fintype, Complex.finrank_real_complex]
    omega
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr ev_surj, ev_surj⟩

-- Both sides of the spacetime field equation are odd. The reference column still detects
-- equality there: right multiplication by the time generator preserves this column.
private lemma odd_inj {a z : Cl} (ha : a ∈ evenOdd Q 1) (hz : z ∈ evenOdd Q 1)
    (h : column a = column z) : a = z := by
  have heq (v : Cl) : column (v * g 0) = column v := by
    rw [column_mul, column_time]; simp [column, u]
  have ht : (⟨a * g 0, oo ha (ι_mem_evenOdd_one Q (b 0))⟩ : even Q) =
      ⟨z * g 0, oo hz (ι_mem_evenOdd_one Q (b 0))⟩ := ev_bij.1 (by
    change column (a * g 0) = column (z * g 0); rwa [heq, heq])
  have := congrArg (fun x : even Q => x.val * g 0) ht
  simpa only [mul_assoc, time_sq, mul_one] using this

private def phi : even Q ≃ₗ[ℝ] S := LinearEquiv.ofBijective ev ev_bij

private lemma spin_sq : J ^ 2 = -1 := by
  apply ev_bij.1
  rw [pow_two]
  change column ((J : Cl) * J) = column (-1)
  rw [column_mul_J, column_J, map_neg, smul_smul]
  simp only [Complex.I_mul_I, neg_smul, one_smul, neg_inj]
  change Pi.single 0 (1 : ℂ) = (rep 1).col 0
  rw [map_one]
  funext i; fin_cases i <;> norm_num [Pi.single_apply, Matrix.col, Matrix.one_apply]

private lemma volume_spin : (g 0 * g 1 * g 2 * g 3) * (g 3 * g 0) = J := by
  have h3 : g 3 * g 3 = -1 := by
    rw [ι_sq_scalar]; norm_num [Q, Fin.sum_univ_four, b, Pi.single_apply]
  have comm (i j : Fin 4) (hne : i ≠ j) : g i * g j = -(g j * g i) := by
    apply ι_mul_ι_comm_of_isOrtho
    change Q (b i + b j) = Q (b i) + Q (b j)
    fin_cases i <;> fin_cases j <;> norm_num [Q, Fin.sum_univ_four, b, Pi.single_apply] at *
  change _ = g 2 * g 1
  calc
    _ = -(g 0 * g 1 * g 2 * g 0) := by
      rw [← mul_assoc, mul_assoc _ (g 3) (g 3), h3]; simp
    _ = -(g 0 * g 0 * (g 1 * g 2)) := by
      rw [mul_assoc (g 0 * g 1), comm 2 0 (by decide), mul_neg, ← mul_assoc (g 0 * g 1),
        mul_assoc (g 0) (g 1) (g 0), comm 1 0 (by decide)]
      simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = g 2 * g 1 := by rw [time_sq, one_mul, comm 1 2 (by decide), neg_neg]

private lemma field_equation (c : (Fin 8 → ℝ) ≃ₗ[ℝ] even Q) {U : Set V} (hU : IsOpen U)
    (p : V → Fin 8 → ℝ) (hp : ContDiffOn ℝ 1 p U) (A : V → V) (m e : ℝ) (x : V) (hx : x ∈ U) :
    (∑ i, raised i * (c (fderiv ℝ p x (b i)) : Cl)) * J - e • (ι Q (A x) * c (p x)) =
        m • ((c (p x) : Cl) * g 0) ↔
      Complex.I • (∑ i, rep (raised i) *ᵥ fderiv ℝ (fun y => phi (c (p y))) x (b i)) -
        e • (rep (ι Q (A x)) *ᵥ phi (c (p x))) - m • phi (c (p x)) = 0 := by
  let z := c (p x)
  let D : Cl := ∑ i, raised i * (c (fderiv ℝ p x (b i)) : Cl)
  have hD : D ∈ evenOdd Q 1 := by
    apply Submodule.sum_mem; intro i _; apply oe _ (c _).property
    by_cases hi : i = 0
    · simpa [raised, hi] using ι_mem_evenOdd_one Q (b 0)
    · simpa [raised, hi] using (evenOdd Q 1).neg_mem (ι_mem_evenOdd_one Q (b i))
  have hL := (evenOdd Q 1).sub_mem (oe hD J.property)
    ((evenOdd Q 1).smul_mem e (oe (ι_mem_evenOdd_one Q (A x)) z.property))
  have hR := (evenOdd Q 1).smul_mem m (eo z.property (ι_mem_evenOdd_one Q (b 0)))
  have heq : D * J - e • (ι Q (A x) * z) = m • ((z : Cl) * g 0) ↔
      column (D * J - e • (ι Q (A x) * z)) = column (m • ((z : Cl) * g 0)) :=
    ⟨congrArg column, odd_inj hL hR⟩
  change (_ : Cl) = _ ↔ _; rw [heq, sub_eq_zero, map_sub, map_smul, map_smul,
    column_mul_J, column_mul, column_mul, column_time]
  let T := (c.trans phi).toContinuousLinearEquiv.toContinuousLinearMap
  have hdiff := (hp.differentiableOn (by norm_num) x hx).differentiableAt (hU.mem_nhds hx)
  have hd (i : Fin 4) : fderiv ℝ (fun y => phi (c (p y))) x (b i) =
      phi (c (fderiv ℝ p x (b i))) :=
    congrArg (fun l : V →L[ℝ] S => l (b i)) (T.fderiv_comp_left hdiff)
  simp only [D, map_sum, column_mul, hd]; simp [z, phi, ev, column, u]

/-- **Dirac–Hestenes equivalence.** In real spacetime algebra with signature $(+,-,-,-)$, let
$M$ be the standard Dirac matrix representation, $u_0=(1,0,0,0)^{\mathsf T}$, and
$J=I\sigma_3=\gamma_2\gamma_1$, where $I=\gamma_0\gamma_1\gamma_2\gamma_3$ and
$\sigma_3=\gamma_3\gamma_0$. The map $\Phi(a)=M(a)u_0$ from the even subalgebra to
$\mathbb C^4$ is a real-linear isomorphism. It intertwines left even multiplication with
the matrix action, and right multiplication by $J$ with multiplication by the imaginary unit.
In particular $M(\gamma_0)u_0=u_0$, $M(J)u_0=i u_0$, and $J^2=-1$.

On any open spacetime region, let $\psi$ be a continuously differentiable even field and $A$
a continuous vector potential. For real mass $m$ and charge $e$, the equation
$(\nabla\psi)J-eA\psi=m\psi\gamma_0$ is equivalent pointwise to the matrix equation
$i M(\gamma^\mu)\partial_\mu\Psi-eM(A)\Psi-m\Psi=0$ for $\Psi=\Phi(\psi)$. The reciprocal
frame has a minus sign on each spatial derivative. The field may be expressed in any real
linear coordinate system of the even algebra.

Source: D. Hestenes, *Real Spinor Fields*, J. Math. Phys. 8 (1967), §§2, 4–5, 7–8,
(2.3)–(2.6), (4.13), (5.1), (7.1)–(7.2), and (8.10), pp. 6, 10, 15, 17–18 of the
[author’s copy](https://davidhestenes.net/geocalc/pdf/RealSpinorFields.pdf), for the spin
bivector and the relation between even and matrix spinors.
The first-column isomorphism and the pointwise equivalence for the displayed equation are
derived here. Hestenes's (5.1) is equivalent to the displayed equation with $m$ and $e$ replaced
by $-m$ and $-e$. -/
theorem dirac_hestenes_equivalence :
    let V := Fin 4 → ℝ
    let Q := QuadraticMap.weightedSumSquares ℝ (![1, -1, -1, -1] : Fin 4 → ℝ)
    let b := fun i : Fin 4 => Pi.single i (1 : ℝ)
    let g := fun i : Fin 4 => ι Q (b i)
    let r := fun i : Fin 4 => if i = 0 then g i else -g i
    let u : Fin 4 → ℂ := Pi.single 0 1
    ∃ (M : CliffordAlgebra Q →ₐ[ℝ] Matrix (Fin 4) (Fin 4) ℂ)
      (Φ : even Q ≃ₗ[ℝ] (Fin 4 → ℂ)) (J : even Q),
      (∀ v, M (ι Q v) = !![(v 0 : ℂ), 0, v 3, v 1 - v 2 * Complex.I;
        0, v 0, v 1 + v 2 * Complex.I, -(v 3 : ℂ);
        -(v 3 : ℂ), -(v 1 : ℂ) + v 2 * Complex.I, -(v 0 : ℂ), 0;
        -(v 1 : ℂ) - v 2 * Complex.I, v 3, 0, -(v 0 : ℂ)]) ∧
      (↑J : CliffordAlgebra Q) = g 2 * g 1 ∧
      (g 0 * g 1 * g 2 * g 3) * (g 3 * g 0) = J ∧ J ^ 2 = -1 ∧
      M (g 0) *ᵥ u = u ∧ M J *ᵥ u = Complex.I • u ∧
      (∀ z, Φ z = M z *ᵥ u) ∧ (∀ a z, Φ (a * z) = M a *ᵥ Φ z) ∧
      (∀ z, Φ (z * J) = Complex.I • Φ z) ∧
      (∀ (c : (Fin 8 → ℝ) ≃ₗ[ℝ] even Q) (U : Set V) (_ : IsOpen U)
        (p : V → Fin 8 → ℝ) (_ : ContDiffOn ℝ 1 p U) (A : V → V) (_ : ContinuousOn A U)
        (m e : ℝ) (x : V), x ∈ U →
        ((∑ i, r i * (c (fderiv ℝ p x (b i)) : CliffordAlgebra Q)) * J -
          e • (ι Q (A x) * c (p x)) = m • ((c (p x) : CliffordAlgebra Q) * g 0) ↔
          Complex.I • (∑ i, M (r i) *ᵥ fderiv ℝ (fun y => Φ (c (p y))) x (b i)) -
            e • (M (ι Q (A x)) *ᵥ Φ (c (p x))) - m • Φ (c (p x)) = 0)) := by
  dsimp only
  refine ⟨rep, phi, J, rep_vec, rfl, volume_spin, spin_sq, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change rep (g 0) *ᵥ u = u
    simpa [column, u] using column_time
  · change rep (J : Cl) *ᵥ u = Complex.I • u
    simpa [column, u] using column_J
  · intro z; simp [phi, ev, column]
  · intro a z; exact column_mul a z
  · exact fun z => column_mul_J z
  · intro c U hU p hp A _ m e x hx; exact field_equation c hU p hp A m e x hx

end DiracHestenes
