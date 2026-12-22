/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Pump–leak models of cell volume

The dimensionless pump–leak model of Y. Mori (J. Math. Biol. 65 (2012) 875–918): a cell of
volume `v` holds `N` ion species with concentrations `c k` and valences `z k`, and an amount
`A` of impermeant solute of valence `zImp`. The membrane potential `φ` is an algebraic variable
fixed by electroneutrality. The module states the free energy identity, the dichotomy for
linear fluxes (one globally stable steady state, or unbounded swelling), its version for a
two-membrane epithelial cell, and the existence and stability of a steady state for general
fluxes and weak pumps.
-/

@[expose] public section

open Filter Matrix
open scoped Topology

namespace WantedExt.Biology.PumpLeakCellVolumeWanted

variable {N : ℕ}

/-- A **pump–leak system** with `N` ion species, in the dimensionless form of the source: the
ion valences `z k`, the valence `zImp` and the amount `A` of the intracellular impermeant
solute, the total outward ion flux `ionFlux c φ k` (passive plus active flux of ion `k` at
intracellular concentrations `c` and membrane potential `φ`) and the outward water flux
`waterFlux c v` at concentrations `c` and cell volume `v`. The state evolves by
`d(v c_k)/dt = -ionFlux c φ k`, `dv/dt = -waterFlux c v`, under electroneutrality
`∑ₖ z_k c_k + zImp A / v = 0` (`IsSolutionOn`). -/
structure System (N : ℕ) where
  /-- The valence `z_k` of ion species `k`. -/
  z : Fin N → ℝ
  /-- The valence of the impermeant intracellular solute. -/
  zImp : ℝ
  /-- The amount of impermeant intracellular solute. -/
  A : ℝ
  /-- The total outward flux of each ion at concentrations `c` and potential `φ`. -/
  ionFlux : (Fin N → ℝ) → ℝ → Fin N → ℝ
  /-- The outward water flux at concentrations `c` and volume `v`. -/
  waterFlux : (Fin N → ℝ) → ℝ → ℝ

/-- A state `(c, v, φ)`: the intracellular ion concentrations `c`, the cell volume `v` and the
membrane potential `φ`. -/
abbrev State (N : ℕ) := (Fin N → ℝ) × ℝ × ℝ

/-- An admissible pair `(c, v)`: every concentration `c_k` and the volume `v` are positive and
the cell is electroneutral, `∑ₖ z_k c_k + zImp A / v = 0`. -/
def IsAdmissible (S : System N) (c : Fin N → ℝ) (v : ℝ) : Prop :=
  (∀ k, 0 < c k) ∧ 0 < v ∧ ∑ k, S.z k * c k + S.zImp * S.A / v = 0

/-- The consistent states `(c, v, φ)`, from which the system can start: `(c, v)` is admissible
(`IsAdmissible`) and the potential carries no net current, `∑ₖ z_k ionFlux c φ k = 0`. -/
def consistentStates (S : System N) : Set (State N) :=
  {y | IsAdmissible S y.1 y.2.1 ∧ ∑ k, S.z k * S.ionFlux y.1 y.2.2 k = 0}

/-- `y = (c, v, φ)` **solves the system on the time set `I`**: the potential `φ` is continuous on
`I`, and at every `t ∈ I` the pair `(c(t), v(t))` is admissible (positive and electroneutral,
`IsAdmissible`), each ion amount `v c_k` has derivative `-ionFlux (c t) (φ t) k` within `I`, and
`v` has derivative `-waterFlux (c t) (v t)` within `I`. -/
def IsSolutionOn (S : System N) (I : Set ℝ) (y : ℝ → State N) : Prop :=
  ContinuousOn (fun t => (y t).2.2) I ∧
    ∀ t ∈ I, IsAdmissible S (y t).1 (y t).2.1 ∧
      (∀ k, HasDerivWithinAt (fun s => (y s).2.1 * (y s).1 k)
        (-S.ionFlux (y t).1 (y t).2.2 k) I t) ∧
      HasDerivWithinAt (fun s => (y s).2.1) (-S.waterFlux (y t).1 (y t).2.1) I t

/-- A **steady state** `(c, v, φ)`: `(c, v)` is admissible (positive and electroneutral,
`IsAdmissible`) and every ion flux and the water flux vanish. -/
def IsSteadyState (S : System N) (y : State N) : Prop :=
  IsAdmissible S y.1 y.2.1 ∧ S.ionFlux y.1 y.2.2 = 0 ∧ S.waterFlux y.1 y.2.1 = 0

/-- Every consistent state (`consistentStates`) is the initial value of a global solution
(a solution on `[0, ∞)`, `IsSolutionOn`). -/
def AllSolutionsGlobal (S : System N) : Prop :=
  ∀ y₀ ∈ consistentStates S, ∃ y, IsSolutionOn S (Set.Ici 0) y ∧ y 0 = y₀

/-- **Stability** of a state `ys` in the source's sense: for every `ε > 0` there is `δ > 0` such
that every consistent state `y₀` (`consistentStates`) within `δ` of `ys` is the initial value of
a global solution (a solution on `[0, ∞)`, `IsSolutionOn`), and every solution on an interval
`[0, T)` starting at `y₀` stays within `ε` of `ys`. Distances on `(c, v, φ)` are sup
distances. -/
def IsStable (S : System N) (ys : State N) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ y₀ ∈ consistentStates S, dist y₀ ys < δ →
    (∃ y, IsSolutionOn S (Set.Ici 0) y ∧ y 0 = y₀) ∧
    ∀ T > 0, ∀ y, IsSolutionOn S (Set.Ico 0 T) y → y 0 = y₀ →
      ∀ t ∈ Set.Ico 0 T, dist (y t) ys < ε

/-- **Global asymptotic stability** of `ys`: it is stable (`IsStable`), every consistent state
starts a global solution (`AllSolutionsGlobal`), and every global solution
(a solution on `[0, ∞)`, `IsSolutionOn`) tends to `ys`. -/
def IsGloballyAsymptoticallyStable (S : System N) (ys : State N) : Prop :=
  IsStable S ys ∧ AllSolutionsGlobal S ∧
    ∀ y, IsSolutionOn S (Set.Ici 0) y → Tendsto y atTop (𝓝 ys)

/-- **Exponential approach** to `ys`: there are `r, C, κ > 0` such that every global solution
`y` (a solution on `[0, ∞)`, `IsSolutionOn`) with `dist (y 0) ys < r` satisfies
`dist (y t) ys ≤ C e^{-κ t} dist (y 0) ys` for all `t ≥ 0`. -/
def HasExponentialApproach (S : System N) (ys : State N) : Prop :=
  ∃ r C κ : ℝ, 0 < r ∧ 0 < C ∧ 0 < κ ∧ ∀ y, IsSolutionOn S (Set.Ici 0) y → dist (y 0) ys < r →
    ∀ t, 0 ≤ t → dist (y t) ys ≤ C * Real.exp (-(κ * t)) * dist (y 0) ys

/-- The **reduced vector field** on pairs `(c, v)`, when the potential is the function `pot c`:
`dc_k/dt = (-ionFlux c (pot c) k + c_k waterFlux c v) / v` and `dv/dt = -waterFlux c v`, which
is `d(v c_k)/dt = -ionFlux` and `dv/dt = -waterFlux` solved for `dc/dt`. -/
noncomputable def reducedField (S : System N) (pot : (Fin N → ℝ) → ℝ)
    (x : (Fin N → ℝ) × ℝ) : (Fin N → ℝ) × ℝ :=
  (fun k => (-S.ionFlux x.1 (pot x.1) k + x.1 k * S.waterFlux x.1 x.2) / x.2,
    -S.waterFlux x.1 x.2)

/-- The linearization at the steady state `ys` of the reduced dynamics on the electroneutral
states is **diagonalizable with real negative eigenvalues**: the reduced vector field
`reducedField S pot` has a derivative `D` at `(c*, v*)`, and the tangent space of the
electroneutral states at `(c*, v*)`, the vectors `w = (w_c, w_v)` with
`∑ₖ z_k (w_c)_k - zImp A w_v / v*² = 0` (the kernel of the differential of the charge
`∑ₖ z_k c_k + zImp A / v`), contains `N` linearly independent eigenvectors `b i` of `D` with
negative eigenvalues `ev i`. -/
def HasStableDiagonalLinearization (S : System N) (pot : (Fin N → ℝ) → ℝ)
    (ys : State N) : Prop :=
  ∃ D : ((Fin N → ℝ) × ℝ) →L[ℝ] ((Fin N → ℝ) × ℝ),
    HasFDerivAt (reducedField S pot) D (ys.1, ys.2.1) ∧
    ∃ (b : Fin N → (Fin N → ℝ) × ℝ) (ev : Fin N → ℝ), LinearIndependent ℝ b ∧
      (∀ i, ∑ k, S.z k * (b i).1 k - S.zImp * S.A / ys.2.1 ^ 2 * (b i).2 = 0) ∧
      ∀ i, ev i < 0 ∧ D (b i) = ev i • b i

/-- The **dichotomy of the linear pump–leak model**, for a system `S`, a potential function
`pot` (the potential that carries no net current), extracellular concentrations `ce` and the
vector `q`. Let `f(φ) = ∑ₖ ce_k (e^{-q_k - z_k φ} - 1)`. Then `f` has exactly one minimizer, and
at any minimizer `φmin`:
1. if `f(φmin) < 0`, there is exactly one steady state; it is globally asymptotically stable,
   the approach to it is exponential, and the linearization of the reduced dynamics at it is
   diagonalizable with real negative eigenvalues;
2. if `f(φmin) > 0`, there is no steady state, every consistent state starts a global solution,
   and the volume of every global solution tends to `∞`;
3. if `f(φmin) = 0`, every consistent state starts a global solution, and along every global
   solution the volume tends to `∞` and each concentration `c_k` tends to
   `ce_k e^{-q_k - z_k φmin}`. -/
def LinearDichotomy (S : System N) (pot : (Fin N → ℝ) → ℝ) (ce q : Fin N → ℝ) : Prop :=
  let f : ℝ → ℝ := fun φ => ∑ k, ce k * (Real.exp (-q k - S.z k * φ) - 1)
  (∃! φmin, ∀ φ, f φmin ≤ f φ) ∧
  ∀ φmin, (∀ φ, f φmin ≤ f φ) →
    (f φmin < 0 →
      (∃! ys, IsSteadyState S ys) ∧
      ∀ ys, IsSteadyState S ys →
        IsGloballyAsymptoticallyStable S ys ∧ HasExponentialApproach S ys ∧
          HasStableDiagonalLinearization S pot ys) ∧
    (0 < f φmin →
      (¬ ∃ ys, IsSteadyState S ys) ∧ AllSolutionsGlobal S ∧
        ∀ y, IsSolutionOn S (Set.Ici 0) y → Tendsto (fun t => (y t).2.1) atTop atTop) ∧
    (f φmin = 0 →
      AllSolutionsGlobal S ∧
        ∀ y, IsSolutionOn S (Set.Ici 0) y →
          Tendsto (fun t => (y t).2.1) atTop atTop ∧
            ∀ k, Tendsto (fun t => (y t).1 k) atTop
              (𝓝 (ce k * Real.exp (-q k - S.z k * φmin))))

/-- A **pump–leak model in a fixed bath**: ion valences `z`, extracellular concentrations `ce`,
the valence `zImp` and the amount `A` of the impermeant solute, the passive fluxes `j φ μ` and
the active (pump) fluxes `p φ μ` as functions of the membrane potential `φ` and of the vector of
chemical potential jumps `μ`, and the water flux `jw π` as a function of the osmotic pressure
difference `π`. -/
structure BathModel (N : ℕ) where
  /-- The valence `z_k` of ion species `k`. -/
  z : Fin N → ℝ
  /-- The extracellular concentration of ion species `k`. -/
  ce : Fin N → ℝ
  /-- The valence of the impermeant intracellular solute. -/
  zImp : ℝ
  /-- The amount of impermeant intracellular solute. -/
  A : ℝ
  /-- The passive outward flux `j(φ, μ)`. -/
  j : ℝ → (Fin N → ℝ) → Fin N → ℝ
  /-- The active outward flux `p(φ, μ)`. -/
  p : ℝ → (Fin N → ℝ) → Fin N → ℝ
  /-- The outward water flux `j_w(π_w)`. -/
  jw : ℝ → ℝ

/-- The chemical potential jumps `μ_k = log (c_k / ce_k) + z_k φ`. -/
noncomputable def BathModel.chemPot (M : BathModel N) (c : Fin N → ℝ) (φ : ℝ) : Fin N → ℝ :=
  fun k => Real.log (c k / M.ce k) + M.z k * φ

/-- The osmotic pressure difference `π_w = ∑ₖ ce_k - (∑ₖ c_k + A / v)`. -/
noncomputable def BathModel.osmotic (M : BathModel N) (c : Fin N → ℝ) (v : ℝ) : ℝ :=
  ∑ k, M.ce k - ((∑ k, c k) + M.A / v)

/-- The pump–leak system of a bath model: ion flux `j(φ, μ) + p(φ, μ)` with
`μ_k = log (c_k / ce_k) + z_k φ`, and water flux `j_w(π_w)` with
`π_w = ∑ₖ ce_k - (∑ₖ c_k + A / v)`. -/
noncomputable def BathModel.toSystem (M : BathModel N) : System N where
  z := M.z
  zImp := M.zImp
  A := M.A
  ionFlux c φ := M.j φ (M.chemPot c φ) + M.p φ (M.chemPot c φ)
  waterFlux c v := M.jw (M.osmotic c v)

/-- The free energy `G = v (∑ₖ (c_k (log (c_k / ce_k) - 1) + ce_k) + (A / v) (log (A / v) - 1))`. -/
noncomputable def BathModel.freeEnergy (M : BathModel N) (c : Fin N → ℝ) (v : ℝ) : ℝ :=
  v * ((∑ k, (c k * (Real.log (c k / M.ce k) - 1) + M.ce k)) +
    M.A / v * (Real.log (M.A / v) - 1))

/-- The linear pump–leak model: passive flux `j = L μ` with an `N × N` matrix `L`, constant pump
vector `pv`, and water flux `j_w = ζ π_w`. -/
noncomputable def linearModel (z ce : Fin N → ℝ) (zImp A : ℝ) (L : Matrix (Fin N) (Fin N) ℝ)
    (pv : Fin N → ℝ) (ζ : ℝ) : BathModel N where
  z := z
  ce := ce
  zImp := zImp
  A := A
  j _ μ := L *ᵥ μ
  p _ _ := pv
  jw π := ζ * π

/-- The potential at which the linear model carries no net current:
`φ(c) = -⟨z, L γ + pv⟩ / ⟨z, L z⟩` with `γ_k = log (c_k / ce_k)`. -/
noncomputable def linearPotential (z ce : Fin N → ℝ) (L : Matrix (Fin N) (Fin N) ℝ)
    (pv : Fin N → ℝ) (c : Fin N → ℝ) : ℝ :=
  -(z ⬝ᵥ (L *ᵥ (fun k => Real.log (c k / ce k)) + pv)) / (z ⬝ᵥ (L *ᵥ z))

/-- A **two-membrane epithelial cell**: ion valences `z`, mucosal and serosal concentrations `cm`
and `cs`, the valence `zImp` and amount `A` of the impermeant solute, symmetric conductance
matrices `Lm` and `Ls` and constant pump vectors `pm` and `ps` of the mucosal and serosal
membranes, their hydraulic permeabilities `ζm` and `ζs`, and the fixed mucosal and serosal
potentials `φm` and `φs`. -/
structure EpithelialModel (N : ℕ) where
  /-- The valence `z_k` of ion species `k`. -/
  z : Fin N → ℝ
  /-- The mucosal concentration of ion species `k`. -/
  cm : Fin N → ℝ
  /-- The serosal concentration of ion species `k`. -/
  cs : Fin N → ℝ
  /-- The valence of the impermeant intracellular solute. -/
  zImp : ℝ
  /-- The amount of impermeant intracellular solute. -/
  A : ℝ
  /-- The conductance matrix of the mucosal membrane. -/
  Lm : Matrix (Fin N) (Fin N) ℝ
  /-- The conductance matrix of the serosal membrane. -/
  Ls : Matrix (Fin N) (Fin N) ℝ
  /-- The pump vector of the mucosal membrane. -/
  pm : Fin N → ℝ
  /-- The pump vector of the serosal membrane. -/
  ps : Fin N → ℝ
  /-- The hydraulic permeability of the mucosal membrane. -/
  ζm : ℝ
  /-- The hydraulic permeability of the serosal membrane. -/
  ζs : ℝ
  /-- The mucosal potential. -/
  φm : ℝ
  /-- The serosal potential. -/
  φs : ℝ

/-- The pump–leak system of an epithelial cell: the ion flux is
`Lm μᵐ + Ls μˢ + pm + ps` with `μᵐ_k = log (c_k / cm_k) + z_k (φ - φm)` and
`μˢ_k = log (c_k / cs_k) + z_k (φ - φs)`, and the water flux is `ζm πᵐ + ζs πˢ` with
`πᵐ = ∑ₖ cm_k - (∑ₖ c_k + A / v)` and `πˢ = ∑ₖ cs_k - (∑ₖ c_k + A / v)`. -/
noncomputable def EpithelialModel.toSystem (E : EpithelialModel N) : System N where
  z := E.z
  zImp := E.zImp
  A := E.A
  ionFlux c φ :=
    E.Lm *ᵥ (fun k => Real.log (c k / E.cm k) + E.z k * (φ - E.φm)) +
      E.Ls *ᵥ (fun k => Real.log (c k / E.cs k) + E.z k * (φ - E.φs)) + E.pm + E.ps
  waterFlux c v :=
    E.ζm * (∑ k, E.cm k - ((∑ k, c k) + E.A / v)) +
      E.ζs * (∑ k, E.cs k - ((∑ k, c k) + E.A / v))

/-- The potential at which the epithelial cell carries no net current:
`φ(c) = -⟨z, Lm (γᵐ - φm z) + Ls (γˢ - φs z) + pm + ps⟩ / ⟨z, (Lm + Ls) z⟩` with
`γᵐ_k = log (c_k / cm_k)` and `γˢ_k = log (c_k / cs_k)`. -/
noncomputable def EpithelialModel.potential (E : EpithelialModel N) (c : Fin N → ℝ) : ℝ :=
  -(E.z ⬝ᵥ (E.Lm *ᵥ (fun k => Real.log (c k / E.cm k) - E.φm * E.z k) +
      E.Ls *ᵥ (fun k => Real.log (c k / E.cs k) - E.φs * E.z k) + E.pm + E.ps)) /
    (E.z ⬝ᵥ ((E.Lm + E.Ls) *ᵥ E.z))

/-- The effective extracellular concentrations of an epithelial cell,
`ce_k = (ζm cm_k + ζs cs_k) / (ζm + ζs)`. -/
noncomputable def EpithelialModel.effectiveConc (E : EpithelialModel N) : Fin N → ℝ :=
  fun k => (E.ζm * E.cm k + E.ζs * E.cs k) / (E.ζm + E.ζs)

/-- The effective pump vector of an epithelial cell, `p = pm + ps - Lm βᵐ - Ls βˢ` with
`βᵐ_k = log (cm_k / ce_k) + z_k φm` and `βˢ_k = log (cs_k / ce_k) + z_k φs`, where `ce` is the
effective extracellular concentration (`effectiveConc`). -/
noncomputable def EpithelialModel.effectivePump (E : EpithelialModel N) : Fin N → ℝ :=
  E.pm + E.ps -
    E.Lm *ᵥ (fun k => Real.log (E.cm k / E.effectiveConc k) + E.z k * E.φm) -
    E.Ls *ᵥ (fun k => Real.log (E.cs k / E.effectiveConc k) + E.z k * E.φs)

/-- The `N × N` Jacobian matrix `∂j/∂μ` at `μ = 0` of a flux `j φ`, for fixed potential `φ`:
its `(k, l)` entry is `∂j_k/∂μ_l (φ, 0)`. -/
noncomputable def fluxJacobian (j : ℝ → (Fin N → ℝ) → Fin N → ℝ) (φ : ℝ) :
    Matrix (Fin N) (Fin N) ℝ :=
  Matrix.of fun k l => fderiv ℝ (j φ) 0 (Pi.single l 1) k

/-- **Steady states and global stability of pump–leak models of cell volume.**

`N` ion species have real valences `z_k`, the extracellular concentrations `ce_k` are positive,
and the cell holds an amount `A > 0` of impermeant solute of valence `zImp`. A state is
`(c, v, φ)`: positive intracellular concentrations `c_k`, a positive volume `v` and a membrane
potential `φ`, with electroneutrality `∑ₖ z_k c_k + zImp A / v = 0`. In a bath model the chemical
potential jumps are `μ_k = log (c_k / ce_k) + z_k φ`, the osmotic pressure difference is
`π_w = ∑ₖ ce_k - (∑ₖ c_k + A / v)`, and the state evolves by
`d(v c_k)/dt = -j_k(φ, μ) - p_k(φ, μ)`, `dv/dt = -j_w(π_w)`, with `φ` continuous
(`IsSolutionOn`). Stability is meant on the consistent states, those electroneutral states
whose potential carries no net current (`IsStable`). In items 2 and 4 the valences are not all
zero and `∑ₖ z_k ce_k = 0`.

1. **Free energy identity.** For any valences and any fluxes `j`, `p`, `j_w`, along every
   solution on an interval `[0, T)` the free energy
   `G = v (∑ₖ (c_k (log (c_k / ce_k) - 1) + ce_k) + (A / v) (log (A / v) - 1))` satisfies
   `dG/dt = -∑ₖ μ_k (j_k + p_k) - π_w j_w`. The hypothesis `A > 0` (`_hA`) is the source's; the
   identity does not need it.
2. **Linear fluxes.** Let `j = L μ` with `L` symmetric positive definite, `j_w = ζ π_w` with
   `ζ > 0`, and a constant pump vector `p`. With `q = L⁻¹ p` and
   `f(φ) = ∑ₖ ce_k (e^{-q_k - z_k φ} - 1)`, the dichotomy `LinearDichotomy` holds: `f` has a unique
   minimizer `φmin`; if `f(φmin) < 0` there is exactly one steady state, globally asymptotically
   stable (`IsGloballyAsymptoticallyStable`: stable, every consistent state starts a global
   solution, and every global solution tends to it), approached exponentially
   (`HasExponentialApproach`), with linearization diagonalizable with real negative
   eigenvalues; if `f(φmin) > 0` there is no steady state, every consistent state starts a global
   solution, and the volume tends to `∞` along every global solution; if `f(φmin) = 0` every
   consistent state starts a global solution, and along every global solution the volume tends
   to `∞` and each `c_k` tends to `ce_k e^{-q_k - z_k φmin}`. The linearization is that of the
   reduced dynamics, in which the potential is the one carrying no net current,
   `φ(c) = -⟨z, L γ + p⟩ / ⟨z, L z⟩` with `γ_k = log (c_k / ce_k)`.
3. **Epithelial cells.** For a cell with valences `z_k`, not all zero, and `A > 0`, between mucosal
   and serosal baths with positive concentrations `cm`, `cs`, both satisfying
   `∑ₖ z_k cm_k = ∑ₖ z_k cs_k = 0`, symmetric positive semidefinite
   conductance matrices `Lm`, `Ls` with `L = Lm + Ls` positive definite, constant pumps `pm`, `ps`,
   hydraulic permeabilities `ζm, ζs ≥ 0` with `ζ = ζm + ζs > 0`, and fixed potentials `φm`, `φs`,
   the same dichotomy holds with `ce_k = (ζm cm_k + ζs cs_k) / ζ`,
   `p = pm + ps - Lm βᵐ - Ls βˢ` (`βᵐ_k = log (cm_k / ce_k) + z_k φm`,
   `βˢ_k = log (cs_k / ce_k) + z_k φs`) and `q = L⁻¹ p`. The source assumes `Lm` and `Ls`
   positive semidefinite (`_hLm`, `_hLs`); the statement keeps these hypotheses, though only `L`
   being positive definite enters the reduction to item 2.
4. **General fluxes, weak pumps.** Let `j`, `p` be continuously differentiable functions of
   `(φ, μ)` and `j_w` a continuously differentiable function, with `j(φ, 0) = 0` for all `φ`,
   `j_w(0) = 0`, `j_w'(0) > 0`, and the Jacobian `∂j/∂μ (φ, 0)` symmetric positive definite for
   all `φ`. If `⟨ce, (∂j/∂μ)⁻¹ p⟩ > 0` at `φ = 0`, `μ = 0`, then for all sufficiently small
   `α > 0` the model with pump `α p` has a steady state (with `v > 0`) that is stable
   (`IsStable`) and approached exponentially (`HasExponentialApproach`), in `(c, v, φ)`.

Source: Y. Mori, "Mathematical properties of pump-leak models of cell volume control and
electrolyte balance", Journal of Mathematical Biology 65 (2012), 875–918,
https://doi.org/10.1007/s00285-011-0483-8; numbering of arXiv:1104.4097v2: Section 2 (the
dimensionless model) and Proposition 2.1 (free energy identity); Section 3 (linear fluxes and the
potential carrying no net current), Propositions 3.1 and 3.4 and Theorems 3.5 and 3.7;
Section 3.3 and Theorem 3.8 (epithelial cells); Section 4, with its standing assumption that
`j`, `p` and `j_w` are `C¹`, Definition 4.1 (solutions), Definition 4.5 (stability),
Proposition 4.4 and Theorem 4.8.
The source prints the epithelial pump as `pm + ps - Lm βᵐ - Lm βˢ`; the identity of the
epithelial and linear systems it asserts requires `Ls βˢ`, used here. -/
public theorem_wanted pump_leak_steady_states_and_global_stability :
    -- 1. Free energy identity.
    (∀ (N : ℕ) (M : BathModel N), (∀ k, 0 < M.ce k) → ∀ (_hA : 0 < M.A),
      ∀ T : ℝ, 0 < T → ∀ y : ℝ → State N, IsSolutionOn M.toSystem (Set.Ico 0 T) y →
        ∀ t ∈ Set.Ico 0 T,
          HasDerivWithinAt (fun s => M.freeEnergy (y s).1 (y s).2.1)
            (-(∑ k, M.chemPot (y t).1 (y t).2.2 k *
                (M.j (y t).2.2 (M.chemPot (y t).1 (y t).2.2) k +
                  M.p (y t).2.2 (M.chemPot (y t).1 (y t).2.2) k)) -
              M.osmotic (y t).1 (y t).2.1 * M.jw (M.osmotic (y t).1 (y t).2.1))
            (Set.Ico 0 T) t) ∧
    -- 2. Linear fluxes.
    (∀ (N : ℕ) (z ce : Fin N → ℝ) (zImp A ζ : ℝ) (L : Matrix (Fin N) (Fin N) ℝ)
        (pv : Fin N → ℝ),
      (∀ k, 0 < ce k) → ∑ k, z k * ce k = 0 → (∃ k, z k ≠ 0) → 0 < A → L.PosDef → 0 < ζ →
      LinearDichotomy (linearModel z ce zImp A L pv ζ).toSystem (linearPotential z ce L pv)
        ce (L⁻¹ *ᵥ pv)) ∧
    -- 3. Epithelial cells.
    (∀ (N : ℕ) (E : EpithelialModel N),
      (∀ k, 0 < E.cm k) → (∀ k, 0 < E.cs k) → ∑ k, E.z k * E.cm k = 0 →
      ∑ k, E.z k * E.cs k = 0 → (∃ k, E.z k ≠ 0) → 0 < E.A →
      ∀ (_hLm : E.Lm.PosSemidef) (_hLs : E.Ls.PosSemidef), (E.Lm + E.Ls).PosDef →
      0 ≤ E.ζm → 0 ≤ E.ζs → 0 < E.ζm + E.ζs →
      LinearDichotomy E.toSystem E.potential E.effectiveConc
        ((E.Lm + E.Ls)⁻¹ *ᵥ E.effectivePump)) ∧
    -- 4. General fluxes and weak pumps.
    (∀ (N : ℕ) (z ce : Fin N → ℝ) (zImp A : ℝ) (j p : ℝ → (Fin N → ℝ) → Fin N → ℝ)
        (jw : ℝ → ℝ),
      (∀ k, 0 < ce k) → ∑ k, z k * ce k = 0 → (∃ k, z k ≠ 0) → 0 < A →
      ContDiff ℝ 1 (fun x : ℝ × (Fin N → ℝ) => j x.1 x.2) →
      ContDiff ℝ 1 (fun x : ℝ × (Fin N → ℝ) => p x.1 x.2) → ContDiff ℝ 1 jw →
      (∀ φ, j φ 0 = 0) → jw 0 = 0 → 0 < deriv jw 0 → (∀ φ, (fluxJacobian j φ).PosDef) →
      0 < ce ⬝ᵥ ((fluxJacobian j 0)⁻¹ *ᵥ p 0 0) →
      ∃ α₀ > 0, ∀ α, 0 < α → α < α₀ →
        let S := (BathModel.mk z ce zImp A j (fun φ μ => α • p φ μ) jw).toSystem
        ∃ ys, IsSteadyState S ys ∧ IsStable S ys ∧ HasExponentialApproach S ys)

end WantedExt.Biology.PumpLeakCellVolumeWanted
