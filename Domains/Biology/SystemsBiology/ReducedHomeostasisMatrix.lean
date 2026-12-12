/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.Calculus.ImplicitCofactor
public import MathlibExt.Dynamics.PolynomialNetworks.RealExponent
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# The reduced homeostasis matrix of a mass-action system

Jin and Rempala replace dependent equilibrium equations by the linear conservation laws.
Unlike the full kinetic Jacobian, the Jacobian of this square system can be nonsingular.
We use the real-exponent mass-action field on the positive orthant. The published paper calls
these matrices *modified*; the preprint calls them *reduced*. The conservation rows can be
chosen in any order: choosing the first `d` gives equation (25) of the paper.
-/

@[expose] public section

namespace Domains.Biology.SystemsBiology

open MathlibExt.Biology.Dynamics Matrix Filter
open scoped Topology ContDiff

variable {n : ℕ} {ρ : Type*}

/-- A reduction of a real-exponent network on `n+1` species selects conservation rows and a
linear law for each. Their common kernel is the stoichiometric subspace, and a vector in this
subspace is determined by its entries outside the conservation rows.

Sources: J. Jin and G. A. Rempala, J. Math. Biol. 92, 35 (2026), §4, (21)–(25),
https://doi.org/10.1007/s00285-026-02352-y. -/
structure ConservationReduction (N : RealExponentNetwork (Fin (n + 1)) ρ) where
  /-- The rows where conservation laws take the place of kinetic equations.

Sources: Jin and Rempala (2026), Definition 4.2, https://doi.org/10.1007/s00285-026-02352-y. -/
  rows : Finset (Fin (n + 1))
  /-- For each selected row, the coefficient vector of its conserved linear functional.

Sources: Jin and Rempala (2026), (23)–(25), https://doi.org/10.1007/s00285-026-02352-y. -/
  law : rows → Fin (n + 1) → ℝ
  /-- A displacement belongs to the stoichiometric subspace exactly when every law kills it.

Sources: Jin and Rempala (2026), (23)–(24), https://doi.org/10.1007/s00285-026-02352-y. -/
  mem_iff (v : Fin (n + 1) → ℝ) : v ∈ N.stoichiometricSubspace ↔ ∀ i, law i ⬝ᵥ v = 0
  /-- A stoichiometric displacement vanishing on every retained kinetic coordinate is zero.

Sources: Jin and Rempala (2026), (21)–(22) and (27), https://doi.org/10.1007/s00285-026-02352-y. -/
  detects {v : Fin (n + 1) → ℝ} (hv : v ∈ N.stoichiometricSubspace)
    (hz : ∀ i ∉ rows, v i = 0) : v = 0

namespace ConservationReduction

variable {N : RealExponentNetwork (Fin (n + 1)) ρ} (C : ConservationReduction N) [Fintype ρ]

/-- At rates `k` and state `x`, the extended rate function consists of the conserved totals
`uᵢ · x` in the conservation rows and the corresponding mass-action rates elsewhere.

Sources: Jin and Rempala (2026), equations (39), (43), https://doi.org/10.1007/s00285-026-02352-y. -/
noncomputable def equilibriumMap (k : ρ → ℝ) (x : Fin (n + 1) → ℝ) : Fin (n + 1) → ℝ :=
  fun i => if hi : i ∈ C.rows then C.law ⟨i, hi⟩ ⬝ᵥ x else N.massActionField k x i

/-- At rates `k` and state `x` the reduced Jacobian is the coordinate matrix of the state
    derivative of the extended rate function. At positive states its conservation rows are the
    linear laws and its other rows are the gradients of the retained kinetic equations.

Sources: Jin and Rempala (2026), Definition 4.2, (25), https://doi.org/10.1007/s00285-026-02352-y. -/
noncomputable def reducedJacobian (k : ρ → ℝ) (x : Fin (n + 1) → ℝ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  (fderiv ℝ (C.equilibriumMap k) x).toLinearMap.toMatrix'

/-- At rates `k` and state `x`, delete row `p` and the last (output) column of the reduced
Jacobian, keeping the remaining indices in order. With one species the minor has size zero.

Sources: Jin and Rempala (2026), Definition 4.2, https://doi.org/10.1007/s00285-026-02352-y. -/
noncomputable def reducedHomeostasisMatrix (k : ρ → ℝ) (x : Fin (n + 1) → ℝ) (p : Fin (n + 1)) :
    Matrix (Fin n) (Fin n) ℝ :=
  (C.reducedJacobian k x).submatrix p.succAbove (Fin.last n).succAbove

private def target (M : C.rows → ℝ) : Fin (n + 1) → ℝ :=
  fun i => if hi : i ∈ C.rows then M ⟨i, hi⟩ else 0

private theorem map_eq_target_iff (k : ρ → ℝ) (M : C.rows → ℝ) (x : Fin (n + 1) → ℝ) :
    C.equilibriumMap k x = C.target M ↔
      N.massActionField k x = 0 ∧ ∀ i, C.law i ⬝ᵥ x = M i := by
  constructor
  · intro h
    have hmem : N.massActionField k x ∈ N.stoichiometricSubspace :=
      Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
    refine ⟨C.detects hmem (fun i hi => ?_), fun i => ?_⟩
    · simpa [equilibriumMap, target, hi] using congrFun h i
    · simpa [equilibriumMap, target, i.property] using congrFun h i.val
  · rintro ⟨hf, hM⟩
    ext i
    by_cases hi : i ∈ C.rows
    · simpa [equilibriumMap, target, hi] using hM ⟨i, hi⟩
    · simp [equilibriumMap, target, hi, hf]

/-- If `x₀` is a full mass-action equilibrium at rates `k₀`, then at rates `k` the extended
    rate function equals its base value precisely at the equilibria in `x₀ + S`, where `S` is
    the stoichiometric subspace. This characterization requires no positivity or nondegeneracy.

Sources: Jin and Rempala (2026), equations (23)–(25), (39),
https://doi.org/10.1007/s00285-026-02352-y. -/
theorem equilibriumMap_eq_iff (k k₀ : ρ → ℝ) (x x₀ : Fin (n + 1) → ℝ)
    (h₀ : N.massActionField k₀ x₀ = 0) :
    C.equilibriumMap k x = C.equilibriumMap k₀ x₀ ↔
      N.massActionField k x = 0 ∧ x - x₀ ∈ N.stoichiometricSubspace := by
  have hb := (C.map_eq_target_iff k₀ (fun i => C.law i ⬝ᵥ x₀) x₀).mpr ⟨h₀, fun _ => rfl⟩
  rw [hb, C.map_eq_target_iff, C.mem_iff]
  simp only [dotProduct_sub, sub_eq_zero]

/-- A positive, locally unique smooth branch `g` through `x` at input `t₀` for rates `k(t)`
    and totals `M(t)`: nearby its values are positive full mass-action equilibria with the stated
    totals. It is smooth on a single open neighborhood of `t₀`, and locally every equilibrium
    with those totals lies on its graph.

Sources: Jin and Rempala (2026), (39)–(40), (43)–(44), https://doi.org/10.1007/s00285-026-02352-y. -/
def IsEquilibriumBranch (k : ℝ → ρ → ℝ) (M : ℝ → C.rows → ℝ) (t₀ : ℝ)
    (x : Fin (n + 1) → ℝ) (g : ℝ → Fin (n + 1) → ℝ) : Prop :=
  g t₀ = x ∧ (∃ U : Set ℝ, IsOpen U ∧ t₀ ∈ U ∧ ContDiffOn ℝ ∞ g U) ∧
    (∀ᶠ t in 𝓝 t₀, (∀ j, 0 < g t j) ∧ N.massActionField (k t) (g t) = 0 ∧
      ∀ i, C.law i ⬝ᵥ g t = M t i) ∧
    ∀ᶠ z in 𝓝 (t₀, x), (N.massActionField (k z.1) z.2 = 0 ∧ ∀ i, C.law i ⬝ᵥ z.2 = M z.1 i) ↔
      g z.1 = z.2

private theorem exists_branch {k : ℝ → ρ → ℝ} {M : ℝ → C.rows → ℝ} {t₀ : ℝ}
    {x : Fin (n + 1) → ℝ} (hx : ∀ j, 0 < x j) (heq : N.massActionField (k t₀) x = 0)
    (hM : ∀ i, C.law i ⬝ᵥ x = M t₀ i) (hk : ∀ r, ContDiffAt ℝ ω (fun t => k t r) t₀)
    (hT : ∀ i, ContDiffAt ℝ ω (fun t => M t i) t₀) (p : Fin (n + 1)) {b : ℝ} (hb : b ≠ 0)
    (ht : HasDerivAt (fun t => C.equilibriumMap (k t) x - C.target (M t)) (Pi.single p b) t₀)
    (hJ : (C.reducedJacobian (k t₀) x).det ≠ 0) :
    ∃ g, C.IsEquilibriumBranch k M t₀ x g ∧ (deriv (fun t => g t (Fin.last n)) t₀ = 0 ↔
      (C.reducedHomeostasisMatrix (k t₀) x p).det = 0) := by
  let F (z : ℝ × (Fin (n + 1) → ℝ)) := C.equilibriumMap (k z.1) z.2 - C.target (M z.1)
  have hF : ContDiffAt ℝ ω F (t₀, x) := by
    apply contDiffAt_pi.mpr
    intro i
    by_cases hi : i ∈ C.rows
    · simp only [F, equilibriumMap, target, Pi.sub_apply, dite_eq_left hi, dotProduct]
      apply ContDiffAt.sub
      · fun_prop
      · exact (hT ⟨i, hi⟩).comp (t₀, x) contDiffAt_fst
    · have hkc (r : ρ) : ContDiffAt ℝ ω (fun z : ℝ × (Fin (n + 1) → ℝ) => k z.1 r) (t₀, x) :=
        (hk r).comp (t₀, x) contDiffAt_fst
      simp only [F, equilibriumMap, target, Pi.sub_apply, dite_eq_right hi, sub_zero,
        RealExponentNetwork.massActionField, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      fun_prop (disch := exact (hx _).ne')
  have hstate : (fderiv ℝ (fun y => F (t₀, y)) x).toLinearMap.toMatrix' =
      C.reducedJacobian (k t₀) x := by
    simp [F, reducedJacobian, fderiv_sub_const]
  have hzero : F (t₀, x) = 0 := sub_eq_zero.mpr ((C.map_eq_target_iff ..).mpr ⟨heq, hM⟩)
  obtain ⟨g, hg, hs, hu, hl, hd⟩ := hF.exists_implicit_deriv_eq_zero_iff_minor (by simp) p hb ht
    (by rw [hstate]; exact hJ)
  obtain ⟨W, hW, hsW⟩ := hs.contDiffOn (m := ∞) le_top (fun _ => rfl)
  obtain ⟨U, hUW, hU, htU⟩ := mem_nhds_iff.mp hW
  have hpos : ∀ᶠ t in 𝓝 t₀, ∀ j, 0 < g t j := by
    apply Filter.eventually_all.mpr
    intro j
    exact continuousAt_const.eventually_lt ((continuous_apply j).continuousAt.comp hs.continuousAt)
      (by simpa [hg] using hx j)
  refine ⟨g, ⟨hg, ⟨U, hU, htU, hsW.mono hUW⟩, ?_, ?_⟩, ?_⟩
  · filter_upwards [hl, hpos] with t h hp
    exact ⟨hp, (C.map_eq_target_iff ..).mp (sub_eq_zero.mp (h.trans hzero))⟩
  · filter_upwards [hu] with z hz
    simpa only [hzero, F, sub_eq_zero, C.map_eq_target_iff] using hz
  · simpa only [hstate, reducedHomeostasisMatrix] using hd (Fin.last n)

/-- **Rate-constant input.** In a finite real-exponent mass-action network with conservation
    reduction `C`, let `x` be a positive equilibrium at rates `k`, with nonsingular reduced
    Jacobian. Suppose reaction `r` changes only retained species `p`, by `c ≠ 0`. Vary only
    `k r`, keeping all totals fixed at their values at `x`. There is a positive locally unique
    smooth equilibrium branch through `x`; its last species has zero derivative at `k r` if and
    only if the reduced homeostasis matrix for `p` is singular. The version with arbitrary real
    rate coefficients, real exponents on positive states, and possibly no conservation rows is
    derived here.

Sources: Jin and Rempala (2026), Definitions 4.2, 4.6 and Theorem 4.7,
https://doi.org/10.1007/s00285-026-02352-y (Theorem 4.5 in arXiv:2407.11248). -/
theorem rate_homeostasis_iff [DecidableEq ρ] (k : ρ → ℝ) (x : Fin (n + 1) → ℝ)
    (hx : ∀ j, 0 < x j) (heq : N.massActionField k x = 0) (r : ρ) (p : Fin (n + 1))
    (hp : p ∉ C.rows) {c : ℝ} (hc : c ≠ 0) (hr : N.reactionVector r = Pi.single p c)
    (hJ : (C.reducedJacobian k x).det ≠ 0) :
    ∃ g, C.IsEquilibriumBranch (Function.update k r) (fun _ i => C.law i ⬝ᵥ x) (k r) x g ∧
      (deriv (fun t => g t (Fin.last n)) (k r) = 0 ↔
        (C.reducedHomeostasisMatrix k x p).det = 0) := by
  let a := ∏ j, x j ^ N.src r j
  have ha : 0 < a := Finset.prod_pos fun j _ => Real.rpow_pos_of_pos (hx j) _
  have hin : HasDerivAt (fun t => N.massActionField (Function.update k r t) x)
      (a • N.reactionVector r) (k r) := by
    let w (s : ρ) := (k s * ∏ j, x j ^ N.src s j) • N.reactionVector s
    have split (t : ℝ) : N.massActionField (Function.update k r t) x =
        (∑ s ∈ Finset.univ.erase r, w s) + (t * a) • N.reactionVector r := by
      unfold RealExponentNetwork.massActionField
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
      congr 1
      · apply Finset.sum_congr rfl
        intro s hs
        simp [w, Function.update_of_ne (Finset.ne_of_mem_erase hs)]
      · simp [a]
    apply hasDerivAt_pi.mpr
    intro i
    simp only [split, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    simpa only [one_mul, id_eq] using
      (((hasDerivAt_id (k r)).mul_const a).mul_const (N.reactionVector r i)).const_add
        ((∑ s ∈ Finset.univ.erase r, w s) i)
  have hparam : HasDerivAt (fun t => C.equilibriumMap (Function.update k r t) x -
      C.target (fun i => C.law i ⬝ᵥ x)) (Pi.single p (a * c)) (k r) := by
    apply hasDerivAt_pi.mpr
    intro i
    by_cases hi : i ∈ C.rows
    · have hip : i ≠ p := fun h => hp (h ▸ hi)
      simp [equilibriumMap, target, hi, Pi.single_eq_of_ne hip, hasDerivAt_const]
    · have hv := hasDerivAt_pi.mp hin i
      by_cases hip : i = p
      · subst i
        simpa [equilibriumMap, target, hi, hr, smul_eq_mul] using hv
      · simpa [equilibriumMap, target, hi, hr, Pi.single_eq_of_ne hip] using hv
  simpa using C.exists_branch (k := Function.update k r) (M := fun _ i => C.law i ⬝ᵥ x)
    hx (by simpa using heq) (fun _ => rfl) (fun s => by
      by_cases h : s = r
      · subst s; simp only [Function.update_self]; exact contDiffAt_id
      · simp only [Function.update_of_ne h]; exact contDiffAt_const)
    (fun _ => contDiffAt_const) p (mul_ne_zero ha.ne' hc) hparam (by simpa using hJ)

/-- **Conserved-total input.** In a finite real-exponent mass-action network with conservation
    reduction `C`, fix the rates `k` and a positive equilibrium `x` whose reduced Jacobian is
    nonsingular. Vary only the total belonging to conservation row `i`. The positive locally
    unique smooth equilibrium branch through `x` has zero last-coordinate derivative at the
    original total `uᵢ · x` exactly when the minor deleting row `i` and the last column is singular.
    The version for arbitrary real rate coefficients and real exponents on positive states is
    derived here. A total input requires a selected row `i`; there is none if `C.rows` is empty.

Sources: Jin and Rempala (2026), Definition 4.11 and Theorem 4.13,
https://doi.org/10.1007/s00285-026-02352-y (Theorem 4.9 in arXiv:2407.11248). -/
theorem total_robustness_iff (k : ρ → ℝ) (x : Fin (n + 1) → ℝ) (hx : ∀ j, 0 < x j)
    (heq : N.massActionField k x = 0) (hJ : (C.reducedJacobian k x).det ≠ 0) (i : C.rows) :
    let M := fun j => C.law j ⬝ᵥ x
    ∃ g, C.IsEquilibriumBranch (fun _ => k) (Function.update M i) (M i) x g ∧
      (deriv (fun t => g t (Fin.last n)) (M i) = 0 ↔
        (C.reducedHomeostasisMatrix k x i).det = 0) := by
  let M := fun j => C.law j ⬝ᵥ x
  have ht : HasDerivAt (fun t => C.equilibriumMap k x - C.target (Function.update M i t))
      (Pi.single i.val (-1)) (M i) := by
    apply hasDerivAt_pi.mpr
    intro j
    by_cases hji : j = i.val
    · subst j
      simpa [target, i.property] using (hasDerivAt_id (M i)).const_sub (C.equilibriumMap k x i)
    · by_cases hj : j ∈ C.rows
      · have hsub : (⟨j, hj⟩ : C.rows) ≠ i := fun h => hji (congrArg Subtype.val h)
        simp [target, hj, Function.update_of_ne hsub, Pi.single_eq_of_ne hji, hasDerivAt_const]
      · simp [target, hj, Pi.single_eq_of_ne hji, hasDerivAt_const]
  exact C.exists_branch (k := fun _ => k) (M := Function.update M i) hx heq (by simp [M])
    (fun _ => contDiffAt_const) (fun j => by
      by_cases h : j = i
      · subst j; simp only [Function.update_self]; exact contDiffAt_id
      · simp only [Function.update_of_ne h]; exact contDiffAt_const)
    i.val (by norm_num) ht hJ

/-- **Complete infinitesimal concentration robustness.** At fixed rates in a finite real-exponent
    network, if `x` is positive, is an equilibrium, and has nonsingular reduced Jacobian, choose
    the locally unique positive equilibrium branch for each conserved total separately. All output
    derivatives vanish if and only if all the corresponding reduced homeostasis minors are singular.
    The version for arbitrary real rate coefficients and real exponents on positive states is
    derived here, including the vacuous equivalence when there are no conservation rows.

Sources: Jin and Rempala (2026), Theorem 4.13, https://doi.org/10.1007/s00285-026-02352-y. -/
theorem complete_total_robustness_iff (k : ρ → ℝ) (x : Fin (n + 1) → ℝ) (hx : ∀ j, 0 < x j)
    (heq : N.massActionField k x = 0) (hJ : (C.reducedJacobian k x).det ≠ 0) :
    let M := fun j => C.law j ⬝ᵥ x
    ∃ g : C.rows → ℝ → Fin (n + 1) → ℝ,
      (∀ i, C.IsEquilibriumBranch (fun _ => k) (Function.update M i) (M i) x (g i)) ∧
      ((∀ i, deriv (fun t => g i t (Fin.last n)) (M i) = 0) ↔
        ∀ i : C.rows, (C.reducedHomeostasisMatrix k x i).det = 0) := by
  choose g hbranch hd using C.total_robustness_iff k x hx heq hJ
  exact ⟨g, hbranch, forall_congr' hd⟩

end ConservationReduction
end Domains.Biology.SystemsBiology
