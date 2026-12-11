/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.PlanarStability
public import MathlibExt.Analysis.Calculus.Jacobian
public import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.ODE.ExistUnique

/-!
# Local perturbation analysis

In the formal local perturbation reduction, the slow species does not diffuse and the fast
pool is already uniform. A pulse of finite height and vanishing spatial fraction therefore sees
the same fast pool as the background but contributes nothing to its averaged reaction rate.
These are separate modeling assumptions: setting the slow diffusivity to zero in the PDE does
not by itself mix the fast pool. No convergence theorem for the reaction–diffusion PDE is used.

The coordinates below are global slow, global fast, local slow, in that order. A homogeneous
state has equal first and third coordinates; other zeros of the field are local equilibria.
Strict spectral growth is distinct from coexistence of stable equilibria at finite separation.
-/

@[expose] public section

namespace Biology.LocalPerturbationAnalysis

open Filter Matrix Set Topology
open MetaMathlibExt (jacobianMatrix)

/-- Given slow and fast state spaces `S,V` and reaction rates `f : S → V → S` and
`g : S → V → V`, the local perturbation field sends `(u,v,l)` to
`(f(u,v), g(u,v), f(l,v))`. The model assumes no slow diffusion, a uniform fast pool and a
pulse of zero spatial fraction. A product `S` duplicates every slow component, not the pool.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, §3.1, Eqs. (2a–e)
and Appendix 8, https://doi.org/10.1007/s00285-021-01550-0. -/
def vectorField {S V : Type*} (f : S → V → S) (g : S → V → V) (x : S × V × S) : S × V × S :=
  (f x.1 x.2.1, g x.1 x.2.1, f x.2.2 x.2.1)

/-- For arbitrary real rates `f,g`, the scalar LPA field in coordinates `(u,v,l)` is
`(f(u,v), g(u,v), f(l,v))`: `l` is the slow concentration at the pulse and `v` is shared.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, §3.1 and Appendix 8,
https://doi.org/10.1007/s00285-021-01550-0. -/
def scalarField (f g : ℝ → ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let r := vectorField f g (x 0, x 1, x 2)
  ![r.1, r.2.1, r.2.2]

/-- For fixed real background `u`, shared pool `v`, finite pulse level `l` and arbitrary rates
`f,g`, weight the two fast reaction rates by their spatial fractions `1 − ε` and `ε`, leaving
both slow rates unmixed. As `ε → 0` this three-coordinate field tends to the scalar LPA field.
The limit holds even for the affine extension to all real `ε`.

Sources: derived here from the infinitesimal-width assumption in Liu, Rens and Edelstein-Keshet,
J. Math. Biol. 82 (2021), 28, §3.1, https://doi.org/10.1007/s00285-021-01550-0. -/
theorem tendsto_weightedField (f g : ℝ → ℝ → ℝ) (u v l : ℝ) :
    Tendsto (fun ε : ℝ => ![f u v, (1 - ε) * g u v + ε * g l v, f l v]) (𝓝 0)
      (𝓝 (scalarField f g ![u, v, l])) := by
  apply tendsto_pi_nhds.mpr
  intro i
  fin_cases i
  · exact tendsto_const_nhds
  · have h : Continuous (fun ε : ℝ => (1 - ε) * g u v + ε * g l v) := by fun_prop
    simpa [scalarField, vectorField] using h.tendsto 0
  · exact tendsto_const_nhds

/-- For any real rates `f,g`, real-valued curves `u,v,l` and instant `t`, the vector curve
`(u,v,l)` solves the LPA ODE at `t` iff `u′=f(u,v)`, `v′=g(u,v)`, `l′=f(l,v)` there.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, Appendix 8,
https://doi.org/10.1007/s00285-021-01550-0. -/
theorem hasDerivAt_scalarField_iff (f g : ℝ → ℝ → ℝ) (u v l : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun s => ![u s, v s, l s]) (scalarField f g ![u t, v t, l t]) t ↔
      HasDerivAt u (f (u t) (v t)) t ∧ HasDerivAt v (g (u t) (v t)) t ∧
        HasDerivAt l (f (l t) (v t)) t := by
  rw [hasDerivAt_pi]
  constructor
  · intro h
    exact ⟨h 0, h 1, h 2⟩
  · rintro ⟨hu, hv, hl⟩ i
    fin_cases i
    · exact hu
    · exact hv
    · exact hl

/-- For real rates `f,g` and levels `u,v,l`, the LPA state is an equilibrium iff `f(u,v)=0`,
`g(u,v)=0` and `f(l,v)=0`. The choice `l=u` gives the homogeneous equilibrium; any distinct
root at the same `v` gives a local equilibrium over that same background.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, §§3.1–3.2 and Appendix 8,
https://doi.org/10.1007/s00285-021-01550-0. -/
theorem scalarField_eq_zero_iff (f g : ℝ → ℝ → ℝ) (u v l : ℝ) :
    scalarField f g ![u, v, l] = 0 ↔ f u v = 0 ∧ g u v = 0 ∧ f l v = 0 := by
  constructor
  · intro h
    exact ⟨congrFun h 0, congrFun h 1, congrFun h 2⟩
  · rintro ⟨hu, hv, hl⟩
    funext i
    fin_cases i <;> simp [scalarField, vectorField, hu, hv, hl]

/-- At fixed parameters, given the set `A` of stable LPA equilibria in `(u,v,l)` coordinates,
the stable regime means that `A` contains a global equilibrium (`l=u`) and that every member
is global. In particular an empty set of stable equilibria is not classified as stable.
Stability is supplied for the state space being studied.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, §3.2 and Table 1,
https://doi.org/10.1007/s00285-021-01550-0. -/
def OnlyGlobalStable (A : Set (Fin 3 → ℝ)) : Prop :=
  (∃ x ∈ A, x 2 = x 0) ∧ ∀ x ∈ A, x 2 = x 0

/-- At fixed parameters, given the set `A` of stable LPA equilibria, the polarizable regime
means that `A` contains both a global state (`l=u`) and a local state (`l≠u`). This definition
does not require both states to have the same background, nor does it specify a PDE basin.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, §3.2 and Table 1,
https://doi.org/10.1007/s00285-021-01550-0. -/
def Polarizable (A : Set (Fin 3 → ℝ)) : Prop :=
  (∃ x ∈ A, x 2 = x 0) ∧ ∃ x ∈ A, x 2 ≠ x 0

/-- At fixed parameters, given sets `E` of admissible LPA equilibria and `U` of unstable ones,
the unstable regime means that each global equilibrium in `E` belongs to `U`. This universal
condition does not assert existence. `U` is supplied, not defined as the complement of strict
linear stability, so a neutral mode need not be counted as growing.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, §3.2 and Table 1,
https://doi.org/10.1007/s00285-021-01550-0. -/
def AllGlobalUnstable (E U : Set (Fin 3 → ℝ)) : Prop := ∀ x ∈ E, x 2 = x 0 → x ∈ U

/-- On `[a,b]` let `(u,v,l)` solve the scalar LPA equations at every instant and let `l(a)=u(a)`.
For each `t ∈ [a,b)`, suppose `u(t)` and `l(t)` both lie in `s` and the slow rate at `v(t)`
is Lipschitz on `s` with the same constant `K`. Then `l=u` throughout the closed interval `[a,b]`.

Sources: derived here by ODE uniqueness from the homogeneous branch in Liu, Rens and
Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, §3.2, https://doi.org/10.1007/s00285-021-01550-0. -/
theorem homogeneous_invariant {f g : ℝ → ℝ → ℝ} {u v l : ℝ → ℝ} {a b : ℝ}
    {s : Set ℝ} {K : NNReal}
    (hsol : ∀ t ∈ Icc a b, HasDerivAt (fun r => ![u r, v r, l r])
      (scalarField f g ![u t, v t, l t]) t)
    (hlip : ∀ t ∈ Ico a b, LipschitzOnWith K (fun y => f y (v t)) s)
    (hmem : ∀ t ∈ Ico a b, l t ∈ s ∧ u t ∈ s) (ha : l a = u a) : EqOn l u (Icc a b) := by
  have hd t ht := (hasDerivAt_scalarField_iff f g u v l t).mp (hsol t ht)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun t y => f y (v t)) (s := fun _ => s)
    hlip (fun t ht => (hd t ht).2.2.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).2.2.hasDerivWithinAt) (fun t ht => (hmem t ht).1)
    (fun t ht => (hd t ht).1.continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).1.hasDerivWithinAt) (fun t ht => (hmem t ht).2) ha

/-- For a scalar LPA solution on `[a,b]` with opposite global reaction rates `f` and `−f`,
`u(t)+v(t)=u(a)+v(a)` for every `t ∈ [a,b]`. This is mass per unit volume; the zero-width
pulse contributes no mass, regardless of its height.

Sources: derived here from Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28,
§3.2, Eq. (3), https://doi.org/10.1007/s00285-021-01550-0. -/
theorem mass_eq_initial {f : ℝ → ℝ → ℝ} {u v l : ℝ → ℝ} {a b : ℝ}
    (hsol : ∀ t ∈ Icc a b, HasDerivAt (fun r => ![u r, v r, l r])
      (scalarField f (fun y z => -f y z) ![u t, v t, l t]) t) :
    ∀ t ∈ Icc a b, u t + v t = u a + v a := by
  have hd (t : ℝ) (ht : t ∈ Icc a b) : HasDerivAt (fun r => u r + v r) 0 t := by
    obtain ⟨hu, hv, -⟩ := (hasDerivAt_scalarField_iff f (fun y z => -f y z) u v l t).mp (hsol t ht)
    simpa only [add_neg_cancel] using hu.fun_add hv
  exact constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (Ico_subset_Icc_self ht)).hasDerivWithinAt)

/-- On the mass level `u+v=m`, for any real `m,t`, rates `f` and curves `u,l`, the reconstructed
curve `(u,m−u,l)` solves the conservative LPA system at `t` iff its two slow components satisfy
`u′=f(u,m−u)` and `l′=f(l,m−u)` there.

Sources: derived here from Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28,
§3.2, Eq. (3), https://doi.org/10.1007/s00285-021-01550-0. -/
theorem conservative_reduction_iff (f : ℝ → ℝ → ℝ) (m : ℝ) (u l : ℝ → ℝ) (t : ℝ) :
    HasDerivAt (fun r => ![u r, m - u r, l r])
      (scalarField f (fun y z => -f y z) ![u t, m - u t, l t]) t ↔
      HasDerivAt u (f (u t) (m - u t)) t ∧ HasDerivAt l (f (l t) (m - u t)) t := by
  rw [hasDerivAt_scalarField_iff f (fun y z => -f y z) u (fun r => m - u r) l t]
  exact ⟨fun h => ⟨h.1, h.2.2⟩, fun ⟨hu, hl⟩ => ⟨hu, hu.const_sub m, hl⟩⟩

/-- In the conservative scalar LPA system restricted to the mass level `u+v=m`, let `u,l` be
the background and pulse concentrations. For any real rate `f` and complex `z`, the reduced
coordinate Jacobian has `z` in its spectrum iff `z` is the derivative at `u` of the well-mixed
rate `y ↦ f(y,m−y)` or the derivative at `l` of the frozen-pool rate `y ↦ f(y,m−u)`.
These coordinate derivatives are taken to be zero when nonexistent. Unlike the ambient criterion,
this spectrum does not include perturbations changing the total mass.

Sources: derived here from Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28,
§§3.1–3.2, Eq. (3), and Appendix 8, https://doi.org/10.1007/s00285-021-01550-0. -/
theorem mem_spectrum_onMass_iff (f : ℝ → ℝ → ℝ) (m u l : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((jacobianMatrix (fun p : Fin 2 → ℝ =>
      ![f (p 0) (m - p 0), f (p 1) (m - p 0)]) ![u, l]).map (algebraMap ℝ ℂ)) ↔
      z = Complex.ofReal (deriv (fun y => f y (m - y)) u) ∨
        z = Complex.ofReal (deriv (fun y => f y (m - u)) l) := by
  let J := jacobianMatrix (fun p : Fin 2 → ℝ =>
    ![f (p 0) (m - p 0), f (p 1) (m - p 0)]) ![u, l]
  have h01 : J 0 1 = 0 := by simp [J, MetaMathlibExt.jacobianMatrix_apply]
  have h00 : J 0 0 = deriv (fun y => f y (m - y)) u := by
    simpa [J, MetaMathlibExt.jacobianMatrix_apply] using
      deriv_comp_const_add (fun y => f y (m - y)) u 0
  have h11 : J 1 1 = deriv (fun y => f y (m - u)) l := by
    simpa [J, MetaMathlibExt.jacobianMatrix_apply] using
      deriv_comp_const_add (fun y => f y (m - u)) l 0
  change z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔ _
  rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_of_triangular (Or.inl h01),
    h00, h11]

/-- Given a real two-by-two well-mixed Jacobian `J` and local slow and fast partial derivatives
`a,b` of the slow reaction, the scalar LPA block matrix has top rows `[J | 0]` and bottom row
`(0,b,a)` in `(u,v,l)` order.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, Appendix 8,
https://doi.org/10.1007/s00285-021-01550-0; the last row is differentiated from the local ODE. -/
def pulseBlock (J : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![J 0 0, J 0 1, 0; J 1 0, J 1 1, 0; 0, b, a]

/-- For real rates `f,g` and levels `u,v,l`, the coordinate Jacobian of the actual LPA field is
`pulseBlock J a b`, where `J` is the global Jacobian and `a=∂₁f(l,v)`, `b=∂₂f(l,v)`.
This coordinate identity also holds off equilibrium, with nonexistent partials totalized to zero.

Sources: derived here by differentiating the local equation in Liu, Rens and Edelstein-Keshet,
J. Math. Biol. 82 (2021), 28, Appendix 8, https://doi.org/10.1007/s00285-021-01550-0. -/
theorem jacobianMatrix_scalarField (f g : ℝ → ℝ → ℝ) (u v l : ℝ) :
    jacobianMatrix (scalarField f g) ![u, v, l] =
      pulseBlock (jacobianMatrix (fun y => ![f (y 0) (y 1), g (y 0) (y 1)]) ![u, v])
        (deriv (fun y => f y v) l) (deriv (f l) v) := by
  have hslow : deriv (fun s => f (l + s) v) 0 = deriv (fun y => f y v) l := by
    simpa only [add_zero] using deriv_comp_const_add (fun y => f y v) l 0
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MetaMathlibExt.jacobianMatrix_apply, scalarField, vectorField, pulseBlock,
      deriv_comp_const_add, hslow]

/-- For any real planar block `J` and local partials `a,b`, a complex number `z` belongs to the
spectrum of the complexified LPA matrix iff it belongs to the complex spectrum of `J` or equals
`a`. This includes a repeated eigenvalue and does not require distinct roots or diagonalizability.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, Appendix 8,
https://doi.org/10.1007/s00285-021-01550-0. -/
theorem mem_spectrum_pulseBlock_iff (J : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) (z : ℂ) :
    z ∈ spectrum ℂ ((pulseBlock J a b).map (algebraMap ℝ ℂ)) ↔
      z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ∨ z = a := by
  simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
  have h : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z -
      (pulseBlock J a b).map (algebraMap ℝ ℂ)).det =
      (algebraMap ℂ (Matrix (Fin 2) (Fin 2) ℂ) z - J.map (algebraMap ℝ ℂ)).det * (z - a) := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_three, Matrix.det_fin_two, pulseBlock]
    ring
  rw [h, mul_eq_zero, sub_eq_zero]

/-- For any `J,a,b`, the scalar LPA block matrix is Hurwitz (all complex eigenvalues have strictly
negative real part) iff the global block `J` is Hurwitz and the local slow derivative `a` is
strictly negative. This tests the full space, not a fixed mass level of a conservative system.

Sources: derived here from the spectrum in Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82
(2021), 28, Appendix 8, https://doi.org/10.1007/s00285-021-01550-0. -/
theorem isHurwitz_pulseBlock_iff (J : Matrix (Fin 2) (Fin 2) ℝ) (a b : ℝ) :
    (pulseBlock J a b).IsHurwitz ↔ J.IsHurwitz ∧ a < 0 := by
  constructor
  · intro h
    exact ⟨fun z hz => h z ((mem_spectrum_pulseBlock_iff ..).2 (Or.inl hz)),
      h a ((mem_spectrum_pulseBlock_iff ..).2 (Or.inr rfl))⟩
  · rintro ⟨hJ, ha⟩ z hz
    rcases (mem_spectrum_pulseBlock_iff ..).1 hz with hz | rfl
    · exact hJ z hz
    · exact ha

/-- If the background matrix `J` is Hurwitz, the LPA block with real local partials `a,b` has
an eigenvalue of strictly positive real part iff `a>0`. At `a=0` the extra mode is neutral,
not growing. At a homogeneous equilibrium `a` is the global slow partial `∂₁f(u,v)`.

Sources: Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28, Appendix 8,
https://doi.org/10.1007/s00285-021-01550-0. -/
theorem growing_pulse_iff {J : Matrix (Fin 2) (Fin 2) ℝ} (hJ : J.IsHurwitz) (a b : ℝ) :
    (∃ z ∈ spectrum ℂ ((pulseBlock J a b).map (algebraMap ℝ ℂ)), 0 < z.re) ↔ 0 < a := by
  constructor
  · rintro ⟨z, hz, hp⟩
    rcases (mem_spectrum_pulseBlock_iff ..).1 hz with hz | rfl
    · exact (not_lt_of_ge (hJ z hz).le hp).elim
    · exact hp
  · intro ha
    exact ⟨a, (mem_spectrum_pulseBlock_iff ..).2 (Or.inr rfl), ha⟩

/-- For real rates `f,g` and global and local levels `u,v,l`, the LPA field vanishes and its
coordinate Jacobian is Hurwitz iff the background is a zero of both rates with Hurwitz global
Jacobian, and `l` is a zero of the frozen slow reaction with negative slow derivative.
`l=u` tests a homogeneous equilibrium; `l≠u` tests a finite-amplitude local equilibrium.
This is a spectral criterion, not a nonlinear stability test at nonhyperbolic points; partial
derivatives use the coordinate Jacobian convention (zero if nonexistent).

Sources: derived here from Liu, Rens and Edelstein-Keshet, J. Math. Biol. 82 (2021), 28,
§3.2 and Appendix 8, https://doi.org/10.1007/s00285-021-01550-0. -/
theorem stable_equilibrium_iff (f g : ℝ → ℝ → ℝ) (u v l : ℝ) :
    scalarField f g ![u, v, l] = 0 ∧ (jacobianMatrix (scalarField f g) ![u, v, l]).IsHurwitz ↔
      f u v = 0 ∧ g u v = 0 ∧
        (jacobianMatrix (fun y => ![f (y 0) (y 1), g (y 0) (y 1)]) ![u, v]).IsHurwitz ∧
        f l v = 0 ∧ deriv (fun y => f y v) l < 0 := by
  rw [scalarField_eq_zero_iff, jacobianMatrix_scalarField, isHurwitz_pulseBlock_iff]
  tauto

end Biology.LocalPerturbationAnalysis
