/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.AndersonSingleLinkageGAC
import MathlibExt.Dynamics.PolynomialNetworks.MassAction
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# Global Attractor Conjecture in stoichiometric dimension at most three

For a mass-action system `ẋ = ∑_r k_r x^{src r} (prod r - src r)` (`N : ReactionNetwork S ρ`,
finitely many species and reactions, integer stoichiometry) with positive rate constants that is
complex balanced at some positive `c*`, and whose stoichiometric subspace has dimension at most
two, with **any number of linkage classes**:

* `no_boundary_clusterPt_of_finrank_le_two`: every `ω`-limit point of a forward trajectory
  starting in the positive orthant is positive;
* `persistent_of_finrank_le_two`: such a trajectory stays uniformly away from the boundary;
* `tendsto_equilibrium_of_finrank_le_two`, `globalAttractor_of_finrank_le_two`: it converges to
  the unique positive equilibrium of its stoichiometric compatibility class.

In stoichiometric dimension at most three (Pantea 2012, Theorem 6.3), the same conclusions hold
(`persistent_of_finrank_le_three_uncond`, `tendsto_equilibrium_of_finrank_le_three_uncond`,
`globalAttractor_of_finrank_le_three`, and the Wanted form `tendsto_equilibrium_of_finrank_three`).

They are first derived (`no_boundary_clusterPt_of_finrank_le_three`,
`persistent_of_finrank_le_three`, `tendsto_equilibrium_of_finrank_le_three`) from
`EdgeRepulsion N k`: every codimension-two coordinate face whose transverse cone touches the
boundary of `ℝ≥0^W` is transversally repulsive (`TransverseRepulsive`, the statement of Pantea's
Lemma 6.1), which is then proved for every weakly reversible network
(`edgeRepulsion_of_isWeaklyReversible`, Sections 8 to 11, by gluing finitely many weighted
transverse masses with a minimum). Codimension-two faces with an interior transverse cone
(`InteriorCone`) are proved repulsive for every weakly reversible network
(`transverseRepulsive_of_cone`, any dimension, from
the cone form `exists_sum_massActionField_nonneg_of_bounds` of the degree lemma). Its weighted form
`exists_weighted_sum_massActionField_nonneg_of_bounds` (species of `W` scaling like `lam ^ g`) is
the tool for the wedges of a boundary cone in each rational tropical direction. The general
reduction, in any
dimension, is `no_boundary_clusterPt_of_transverseRepulsive`: if every non-vertex coordinate face
is transversally repulsive, there are no boundary ω-limit points; persistence then gives
convergence (`persistent_of_forall_clusterPt_pos`, `tendsto_equilibrium_of_persistent`).

Without complex balance (Pantea 2012, consequence of Theorem 5.1): for a weakly reversible network
whose stoichiometric subspace has dimension at most two, every forward trajectory starting in the
positive orthant and bounded on `[0, ∞)` stays uniformly away from the boundary
(`persistent_of_finrank_le_two_of_bounded`, and the Wanted form `persistent_of_finrank_two`).
There every coordinate face, vertices included, is transversally repulsive
(`transverseRepulsive_of_finrank_le_two`), so the vertex case and the pseudo-Helmholtz function
are not needed (`no_boundary_clusterPt_of_forall_transverseRepulsive`, Section 13).

The complex-balanced dimension-two result is the Anderson–Shiu (2010) case of the Global
Attractor Conjecture. The single-linkage case is
`Domains.Biology.Dynamics.AndersonSingleLinkageGAC`, whose boundedness, positivity and
weak-reversibility results are used here.

## Proof

The argument is not Anderson–Shiu's; it works with `ω`-limit points directly and needs neither
invariance of the `ω`-limit set nor any face geometry of the compatibility polytope.

Let `G` be the pseudo-Helmholtz function, nonincreasing along the trajectory and continuous on the
closed orthant, so `G(y) ≤ G(x t)` for every `ω`-limit point `y` and every `t ≥ 0`. Suppose an
`ω`-limit point vanishes somewhere, and choose one, `y₀`, whose zero set `W` is as large as
possible. Then every `ω`-limit point vanishing on `W` is positive off `W`.

* **Vertex case** (`exists_pseudoHelmholtz_lt`): no nonzero stoichiometric vector vanishes on
  `W`. Then `x - y₀` is controlled by `λ = ∑_{s ∈ W} x_s`, and `x log x` beats every linear term,
  so `G(x) < G(y₀)` for positive `x` of the class near `y₀`: impossible at times when the
  trajectory is near `y₀`.
* **Repulsive case** (`TransverseRepulsive`): otherwise, if the face `{x_W = 0}` is transversally
  repulsive, `λ = ∑_{s ∈ W} x_s` can shrink at most by a fixed factor `τ` while `λ` is small and
  the other species stay above a level `m`; the exit argument below then applies verbatim.
* **Facet case** (`transverseRepulsive_of_proportional`, `exists_sum_massActionField_nonneg`):
  in dimension `≤ 2` (and for facets in any dimension), the restrictions to `W` of all
  stoichiometric vectors are proportional, so
  `x(t)_W = λ(t) d` with a fixed `d > 0`. Among the reactions that change the `W`-degree, those of
  smallest source `W`-degree all increase it (a directed path back, from weak reversibility, would
  otherwise contain one of smaller degree), so `λ̇ ≥ 0` while `λ` is small and the other species
  stay above a level `m`. Since `λ(x t)` gets arbitrarily small at arbitrarily late times, the
  trajectory must leave that region through `{x_s ≤ m, s ∉ W}` with `λ` arbitrarily small; a
  compactness argument then produces an `ω`-limit point vanishing on `W` with a coordinate off `W`
  at most `m`, contradicting the choice of `m`.

Without boundary `ω`-limit points, boundedness gives uniform persistence, and the convergence step
is the one of `AndersonSingleLinkageGAC` (whose private helpers are copied in Section 6).

## References

* D. F. Anderson and A. Shiu, "The dynamics of weakly reversible population processes near
  facets", SIAM J. Appl. Math. 70 (2010), 1840–1858.
* C. Pantea, "On the persistence and global stability of mass-action systems", SIAM J. Math.
  Anal. 44 (2012), 1636–1673.
* F. Horn and R. Jackson, "General mass action kinetics", Arch. Rational Mech. Anal. 47 (1972),
  81–116.
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.ComplexBalanced
open ReactionNetwork
open Finset Set Filter
open scoped Topology

namespace Domains.Biology.Dynamics.LowDimMultiLinkageGAC

variable {S ρ : Type*} [Fintype S] [Fintype ρ]

/-! ### Section 1: Trajectory facts -/

/-- Solutions remain inside the stoichiometric compatibility class of their initial state. (Same
proof as the private `solution_sub_mem` of `AndersonSingleLinkageGAC`.) -/
theorem sub_mem_of_solution (N : ReactionNetwork S ρ) (k : ρ → ℝ) {x : ℝ → S → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    {t : ℝ} (ht : 0 ≤ t) : x t - x 0 ∈ N.stoichiometricSubspace := by
  let W := N.stoichiometricSubspace
  let : NormedAddCommGroup ((S → ℝ) ⧸ W) :=
    Submodule.Quotient.normedAddCommGroup (S := W) (hS := W.isClosed_of_finiteDimensional)
  let q := W.mkQ.toContinuousLinearMap
  have hd (u : ℝ) (hu : 0 ≤ u) :
      HasDerivAt (fun v => q (x v)) (q (N.massActionField k (x u))) u :=
    q.hasFDerivAt.comp_hasDerivAt u (hx u hu)
  have hz (u : ℝ) : q (N.massActionField k (x u)) = 0 := by
    change W.mkQ (N.massActionField k (x u)) = 0
    rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
    exact N.massActionField_mem k (x u)
  have hd0 (u : ℝ) (hu : 0 ≤ u) := (hd u hu).congr_deriv (hz u)
  have he : q (x t) = q (x 0) :=
    eq_of_has_deriv_right_eq
      (fun u hu => (hd0 u hu.1).hasDerivWithinAt)
      (fun u _ => (hasDerivAt_const u (q (x 0))).hasDerivWithinAt)
      (fun u hu => (hd0 u hu.1).continuousAt.continuousWithinAt)
      continuousOn_const rfl t ⟨ht, le_rfl⟩
  have hz : W.mkQ (x t - x 0) = 0 := by
    change q (x t - x 0) = 0
    rw [map_sub, he, sub_self]
  rwa [← LinearMap.mem_ker, Submodule.ker_mkQ] at hz

/-- The pseudo-Helmholtz function is continuous on all of `S → ℝ` (with `Real.log 0 = 0`). -/
theorem continuous_pseudoHelmholtz (cstar : S → ℝ) :
    Continuous (fun z : S → ℝ => pseudoHelmholtz cstar z) := by
  unfold pseudoHelmholtz
  refine continuous_finsetSum _ fun s _ => ?_
  have h1 : Continuous fun z : S → ℝ => z s * Real.log (z s) :=
    Real.continuous_mul_log.comp (continuous_apply s)
  have h2 : (fun z : S → ℝ => z s * (Real.log (z s) - Real.log (cstar s) - 1)) =
      fun z => z s * Real.log (z s) - z s * (Real.log (cstar s) + 1) := by
    funext z; ring
  rw [h2]
  exact h1.sub ((continuous_apply s).mul continuous_const)

omit [Fintype S] in
/-- If a trajectory eventually stays in a closed set, so does each of its cluster points. -/
theorem mem_of_mapClusterPt {x : ℝ → S → ℝ} {F : Set (S → ℝ)} (hF : IsClosed F)
    (hev : ∀ t, 0 ≤ t → x t ∈ F) {y : S → ℝ} (hy : MapClusterPt y atTop x) : y ∈ F :=
  hF.mem_of_mapClusterPt hy ((eventually_ge_atTop 0).mono hev)

omit [Fintype S] in
/-- A trajectory staying in a compact set that visits a closed set at arbitrarily late times has
a cluster point in that closed set. -/
theorem exists_mapClusterPt_mem {x : ℝ → S → ℝ} {K F : Set (S → ℝ)} (hK : IsCompact K)
    (hF : IsClosed F) (hxK : ∀ t, 0 ≤ t → x t ∈ K) (hfreq : ∃ᶠ t in atTop, x t ∈ F) :
    ∃ y ∈ F, MapClusterPt y atTop x := by
  let f : Filter ℝ := atTop ⊓ 𝓟 {t | x t ∈ F}
  have : f.NeBot := Filter.frequently_iff_neBot.mp hfreq
  have hle : Filter.map x f ≤ 𝓟 (K ∩ F) := by
    rw [Filter.le_principal_iff, Filter.mem_map]
    have h1 : {t : ℝ | 0 ≤ t} ∈ f := Filter.mem_inf_of_left (Filter.Ici_mem_atTop 0)
    have h2 : {t | x t ∈ F} ∈ f := Filter.mem_inf_of_right (Filter.mem_principal_self _)
    filter_upwards [h1, h2] with t ht1 ht2
    exact ⟨hxK t ht1, ht2⟩
  obtain ⟨y, hy, hcl⟩ := (hK.inter_right hF) hle
  exact ⟨y, hy.2, hcl.mono (Filter.map_mono inf_le_left)⟩

omit [Fintype S] in
/-- Every cluster point of a trajectory along which `pseudoHelmholtz` is antitone has
pseudo-Helmholtz value at most its value at any time `t ≥ 0`. -/
theorem pseudoHelmholtz_le_of_mapClusterPt [Fintype S] {cstar : S → ℝ} {x : ℝ → S → ℝ}
    (hanti : AntitoneOn (fun t => pseudoHelmholtz cstar (x t)) (Ici 0))
    {y : S → ℝ} (hy : MapClusterPt y atTop x) {t : ℝ} (ht : 0 ≤ t) :
    pseudoHelmholtz cstar y ≤ pseudoHelmholtz cstar (x t) := by
  have hF : IsClosed {z : S → ℝ | pseudoHelmholtz cstar z ≤ pseudoHelmholtz cstar (x t)} :=
    isClosed_le (continuous_pseudoHelmholtz cstar) continuous_const
  exact hF.mem_of_mapClusterPt hy ((eventually_ge_atTop t).mono fun u hu =>
    hanti (show t ∈ Ici (0 : ℝ) from ht) (show u ∈ Ici (0 : ℝ) from ht.trans hu) hu)

/-- A finite family of positive reals has a positive common lower bound. -/
theorem exists_pos_le_forall {ι : Type*} [Finite ι] (e : ι → ℝ) (he : ∀ i, 0 < e i) :
    ∃ ε > 0, ∀ i, ε ≤ e i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min e
    exact ⟨e i₀, he i₀, hi₀⟩

/-! ### Section 2: Vertex exclusion -/

/-- **Coercivity of a subspace transverse to a coordinate face.** If no nonzero vector of `V`
vanishes on the coordinates `Z`, then every coordinate of a vector of `V` is bounded by a fixed
multiple of the sum of its absolute values on `Z`. -/
theorem exists_abs_le_sum_of_injective (V : Submodule ℝ (S → ℝ)) (Z : S → Prop) [DecidablePred Z]
    (hinj : ∀ v ∈ V, (∀ s, Z s → v s = 0) → v = 0) :
    ∃ L ≥ 0, ∀ v ∈ V, ∀ s, |v s| ≤ L * ∑ s' ∈ univ.filter Z, |v s'| := by
  let π : V →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v s => if Z s then (v : S → ℝ) s else 0
      map_add' := fun v w => by
        funext s; by_cases h : Z s <;> simp [h]
      map_smul' := fun c v => by
        funext s; by_cases h : Z s <;> simp [h] }
  have hπ : Function.Injective π := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have h0 : (v : S → ℝ) = 0 := hinj v v.2 fun s hs => by
      have := congrFun hv s
      simpa [π, hs] using this
    exact Subtype.ext h0
  let e := (LinearEquiv.ofInjective π hπ).toContinuousLinearEquiv
  let g : LinearMap.range π →L[ℝ] V := e.symm.toContinuousLinearMap
  refine ⟨‖g‖, by positivity, fun v hv s => ?_⟩
  let w : V := ⟨v, hv⟩
  have h1 : |v s| ≤ ‖w‖ := by
    have := norm_le_pi_norm (w : S → ℝ) s
    simpa [w, Real.norm_eq_abs] using this
  have h2 : ‖w‖ ≤ ‖g‖ * ‖e w‖ := by
    have := g.le_opNorm (e w)
    simpa [g] using this
  have h3 : ‖e w‖ ≤ ∑ s' ∈ univ.filter Z, |v s'| := by
    have hn : ‖e w‖ = ‖π w‖ := rfl
    rw [hn]
    refine (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _)).2 fun i => ?_
    by_cases hi : Z i
    · have : |v i| ≤ ∑ s' ∈ univ.filter Z, |v s'| :=
        Finset.single_le_sum (f := fun s' => |v s'|) (fun _ _ => abs_nonneg _)
          (Finset.mem_filter.2 ⟨Finset.mem_univ i, hi⟩)
      simpa [π, hi, w, Real.norm_eq_abs] using this
    · simpa [π, hi] using Finset.sum_nonneg fun s' (_ : s' ∈ univ.filter Z) => abs_nonneg (v s')
  calc |v s| ≤ ‖w‖ := h1
    _ ≤ _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

/-- Scalar convexity bound for a pseudo-Helmholtz summand. -/
theorem scalar_sub_le {c u w : ℝ} (hu : 0 < u) (hw : 0 < w) :
    u * (Real.log u - Real.log c - 1) - w * (Real.log w - Real.log c - 1) ≤
      (Real.log u - Real.log c) * (u - w) := by
  have h := Real.log_le_sub_one_of_pos (div_pos hu hw)
  rw [Real.log_div hu.ne' hw.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h hw.le
  have : w * (u / w - 1) = u - w := by field_simp
  nlinarith

/-- A pseudo-Helmholtz summand at a small concentration is below any prescribed negative slope. -/
theorem scalar_le_neg_mul {c u K : ℝ} (hc : 0 < c) (hu : 0 < u)
    (hsmall : u ≤ c * Real.exp (1 - K)) :
    u * (Real.log u - Real.log c - 1) ≤ -K * u := by
  have hlog : Real.log u ≤ Real.log c + (1 - K) := by
    have := Real.log_le_log hu hsmall
    rwa [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp] at this
  nlinarith

/-- **Vertex exclusion.** Let `y ≥ 0` have a zero coordinate, and suppose that no nonzero vector
of `V` vanishes on the zero set of `y`. Then near `y`, on positive points of `y + V`, the
pseudo-Helmholtz function is strictly smaller than at `y`. -/
theorem exists_pseudoHelmholtz_lt (V : Submodule ℝ (S → ℝ)) {cstar : S → ℝ}
    (hc : ∀ s, 0 < cstar s) {y : S → ℝ} (hy : ∀ s, 0 ≤ y s)
    (hinj : ∀ v ∈ V, (∀ s, y s = 0 → v s = 0) → v = 0) :
    ∃ ε > 0, ∀ z : S → ℝ, z - y ∈ V → (∀ s, 0 < z s) → (∀ s, |z s - y s| < ε) →
      (∃ s, y s = 0) → pseudoHelmholtz cstar z < pseudoHelmholtz cstar y := by
  classical
  obtain ⟨L, hL, hbound⟩ := exists_abs_le_sum_of_injective V (fun s => y s = 0) hinj
  let B : S → ℝ := fun s =>
    |Real.log (y s / 2)| + |Real.log (3 * y s / 2)| + |Real.log (cstar s)|
  have hB : ∀ s, 0 ≤ B s := fun s => by positivity
  let K : ℝ := (∑ s, B s) * L + 1
  let e : S → ℝ := fun s => if y s = 0 then cstar s * Real.exp (1 - K) else y s / 2
  have he : ∀ s, 0 < e s := fun s => by
    by_cases h : y s = 0
    · simp only [e, h, ite_true]; exact mul_pos (hc s) (Real.exp_pos _)
    · simp only [e, h, ite_false]; exact half_pos (lt_of_le_of_ne (hy s) (Ne.symm h))
  obtain ⟨ε, hε, hεe⟩ := exists_pos_le_forall e he
  refine ⟨ε, hε, fun z hzV hz hzy ⟨s₀, hs₀⟩ => ?_⟩
  set lam : ℝ := ∑ s' ∈ univ.filter (fun s => y s = 0), |(z - y) s'| with hlam
  have hlam_pos : 0 < lam := by
    have : |(z - y) s₀| ≤ lam :=
      Finset.single_le_sum (f := fun s' => |(z - y) s'|) (fun _ _ => abs_nonneg _)
        (Finset.mem_filter.2 ⟨Finset.mem_univ s₀, hs₀⟩)
    have h2 : 0 < |(z - y) s₀| := by
      simp only [Pi.sub_apply, hs₀, sub_zero]; exact abs_pos.2 (hz s₀).ne'
    linarith
  have hlam_eq : lam = ∑ s' ∈ univ.filter (fun s => y s = 0), z s' := by
    refine Finset.sum_congr rfl fun s' hs' => ?_
    have h0 : y s' = 0 := (Finset.mem_filter.1 hs').2
    simp [h0, abs_of_pos (hz s')]
  have hterm : ∀ s, z s * (Real.log (z s) - Real.log (cstar s) - 1) -
      y s * (Real.log (y s) - Real.log (cstar s) - 1) ≤
      (if y s = 0 then -K * z s else B s * (L * lam)) := by
    intro s
    by_cases h : y s = 0
    · simp only [h, ite_true, zero_mul, sub_zero]
      have hsm : z s ≤ cstar s * Real.exp (1 - K) := by
        have h1 := hzy s
        have h2 := hεe s
        simp only [e, h, ite_true] at h2
        simp only [h, sub_zero] at h1
        rw [abs_of_pos (hz s)] at h1
        linarith
      exact scalar_le_neg_mul (hc s) (hz s) hsm
    · simp only [h, ite_false]
      have hys : 0 < y s := lt_of_le_of_ne (hy s) (Ne.symm h)
      have hclose : |z s - y s| < y s / 2 := by
        have h2 := hεe s
        simp only [e, h, ite_false] at h2
        linarith [hzy s]
      have hlo : y s / 2 ≤ z s := by linarith [(abs_lt.1 hclose).1]
      have hhi : z s ≤ 3 * y s / 2 := by linarith [(abs_lt.1 hclose).2]
      have hlogz : |Real.log (z s)| ≤ |Real.log (y s / 2)| + |Real.log (3 * y s / 2)| := by
        have a1 := Real.log_le_log (by positivity) hlo
        have a2 := Real.log_le_log (hz s) hhi
        rw [abs_le]
        constructor <;>
          linarith [neg_abs_le (Real.log (y s / 2)), le_abs_self (Real.log (3 * y s / 2)),
            abs_nonneg (Real.log (y s / 2)), abs_nonneg (Real.log (3 * y s / 2))]
      have hlB : |Real.log (z s) - Real.log (cstar s)| ≤ B s := by
        have := abs_sub (Real.log (z s)) (Real.log (cstar s))
        simp only [B]; linarith
      have hv : |z s - y s| ≤ L * lam := by
        have := hbound (z - y) hzV s
        simpa [hlam] using this
      calc _ ≤ (Real.log (z s) - Real.log (cstar s)) * (z s - y s) :=
            scalar_sub_le (hz s) hys
        _ ≤ |Real.log (z s) - Real.log (cstar s)| * |z s - y s| := by
            rw [← abs_mul]; exact le_abs_self _
        _ ≤ B s * (L * lam) :=
            mul_le_mul hlB hv (abs_nonneg _) (hB s)
  have hsum : pseudoHelmholtz cstar z - pseudoHelmholtz cstar y ≤
      ∑ s, (if y s = 0 then -K * z s else B s * (L * lam)) := by
    unfold pseudoHelmholtz
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun s _ => hterm s
  have hsplit : ∑ s, (if y s = 0 then -K * z s else B s * (L * lam)) ≤
      -K * lam + (∑ s, B s) * L * lam := by
    rw [Finset.sum_ite]
    have h1 : ∑ s ∈ univ.filter (fun s => y s = 0), -K * z s = -K * lam := by
      rw [← Finset.mul_sum, hlam_eq]
    have : ∑ s ∈ univ.filter (fun s => ¬ y s = 0), B s * (L * lam) ≤
        ∑ s, B s * (L * lam) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun s _ _ => mul_nonneg (hB s) (mul_nonneg hL hlam_pos.le)
    have h2 : ∑ s, B s * (L * lam) = (∑ s, B s) * L * lam := by
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  have hK : -K * lam + (∑ s, B s) * L * lam = -lam := by simp only [K]; ring
  linarith

/-! ### Section 3: Facet exclusion (the transverse degree argument) -/

omit [Fintype S] [Fintype ρ] in
/-- Along a directed reaction path from a complex of `W`-degree below `D` to one of `W`-degree
at least `D`, some reaction has source of `W`-degree below `D` and changes the `W`-degree. -/
theorem exists_reaction_of_reflTransGen (N : ReactionNetwork S ρ) (W : Finset S) {D : ℕ}
    {a b : S → ℕ} (h : Relation.ReflTransGen N.Reacts a b)
    (ha : ∑ s ∈ W, a s < D) (hb : D ≤ ∑ s ∈ W, b s) :
    ∃ r, ∑ s ∈ W, N.src r s < D ∧ ∑ s ∈ W, N.prod r s ≠ ∑ s ∈ W, N.src r s := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (ha.trans_le hb) (lt_irrefl _)
  | @head a c hac _ ih =>
      by_cases hc : ∑ s ∈ W, c s < D
      · exact ih hc
      · obtain ⟨r, rfl, rfl⟩ := hac
        exact ⟨r, ha, by omega⟩

omit [Fintype S] [Fintype ρ] in
/-- **Weighted path lemma.** For weights `g : S → ℕ`, along a directed reaction path from a complex
of `g`-weighted `W`-degree `∑_{s ∈ W} g_s a_s` below `D` to one of weighted degree at least `D`,
some reaction has source of weighted degree below `D` and changes the weighted degree. -/
theorem exists_reaction_of_reflTransGen_weighted (N : ReactionNetwork S ρ) (W : Finset S)
    (g : S → ℕ) {D : ℕ} {a b : S → ℕ} (h : Relation.ReflTransGen N.Reacts a b)
    (ha : ∑ s ∈ W, g s * a s < D) (hb : D ≤ ∑ s ∈ W, g s * b s) :
    ∃ r, ∑ s ∈ W, g s * N.src r s < D ∧
      ∑ s ∈ W, g s * N.prod r s ≠ ∑ s ∈ W, g s * N.src r s := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (ha.trans_le hb) (lt_irrefl _)
  | @head a c hac _ ih =>
      by_cases hc : ∑ s ∈ W, g s * c s < D
      · exact ih hc
      · obtain ⟨r, rfl, rfl⟩ := hac
        exact ⟨r, ha, by omega⟩

/-- **Transverse growth near a face, weighted (graded) form.** For a weakly reversible network
with positive rate constants and weights `g : S → ℕ`, let each species `s ∈ W` lie between
`lam ^ g s • dlo s` and `lam ^ g s • dhi s` with `dlo > 0` on `W` (the `W`-coordinates scale like
`lam ^ g`), and let the other species lie in `[m, M]` with `m > 0`. Then for all small `lam > 0`
the `g`-weighted `W`-mass `∑_{s ∈ W} g_s x_s` does not decrease. Every monomial of weighted
`W`-degree `D` is between two multiples of `lam ^ D`, and among the reactions that change the
weighted degree, those of smallest source weighted degree all increase it (weak reversibility,
`exists_reaction_of_reflTransGen_weighted`), so they dominate. With `g = 1` this is
`exists_sum_massActionField_nonneg_of_bounds`; with `g = q` on part of `W` and `g = p` on the
rest it controls the wedges of a two-dimensional transverse cone in the rational direction
`p : q` of the tropical (log-log) picture. -/
theorem exists_weighted_sum_massActionField_nonneg_of_bounds (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (W : Finset S) (g : S → ℕ)
    {dlo dhi : S → ℝ} (hdlo : ∀ s ∈ W, 0 < dlo s) (hdhi : ∀ s ∈ W, 0 ≤ dhi s)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ δ > 0, ∀ (x : S → ℝ) (lam : ℝ), 0 < lam → lam < δ →
      (∀ s ∈ W, lam ^ g s * dlo s ≤ x s ∧ x s ≤ lam ^ g s * dhi s) →
      (∀ s ∉ W, m ≤ x s ∧ x s ≤ M) →
        0 ≤ ∑ s ∈ W, (g s : ℝ) * N.massActionField k x s := by
  classical
  let deg : ρ → ℕ := fun r => ∑ s ∈ W, g s * N.src r s
  let Δ : ρ → ℝ := fun r => ∑ s ∈ W, (g s : ℝ) * ((N.prod r s : ℝ) - N.src r s)
  have hΔ : ∀ r, Δ r = ((∑ s ∈ W, g s * N.prod r s : ℕ) : ℝ) - ((deg r : ℕ) : ℝ) := fun r => by
    simp only [Δ, deg, mul_sub, Finset.sum_sub_distrib, Nat.cast_sum, Nat.cast_mul]
  let lo : ρ → ℝ := fun r =>
    k r * (∏ s ∈ W, dlo s ^ N.src r s) * ∏ s ∈ Wᶜ, m ^ N.src r s
  let hi : ρ → ℝ := fun r =>
    k r * (∏ s ∈ W, dhi s ^ N.src r s) * ∏ s ∈ Wᶜ, M ^ N.src r s
  have hlo : ∀ r, 0 < lo r := fun r =>
    mul_pos (mul_pos (hk r) (Finset.prod_pos fun s hs => pow_pos (hdlo s hs) _))
      (Finset.prod_pos fun s _ => pow_pos hm _)
  have hhi : ∀ r, 0 ≤ hi r := fun r =>
    mul_nonneg (mul_nonneg (hk r).le (Finset.prod_nonneg fun s hs => pow_nonneg (hdhi s hs) _))
      (Finset.prod_nonneg fun s _ => pow_nonneg (hm.trans_le hmM).le _)
  -- the rewritten sum
  let A : (S → ℝ) → ρ → ℝ := fun x r => k r * ∏ s, x s ^ N.src r s
  have hsumeq : ∀ x : S → ℝ,
      ∑ s ∈ W, (g s : ℝ) * N.massActionField k x s = ∑ r, A x r * Δ r := by
    intro x
    unfold massActionField
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [A, Δ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  -- monomial bounds
  have hA : ∀ (x : S → ℝ) (lam : ℝ), 0 < lam →
      (∀ s ∈ W, lam ^ g s * dlo s ≤ x s ∧ x s ≤ lam ^ g s * dhi s) →
      (∀ s ∉ W, m ≤ x s ∧ x s ≤ M) → ∀ r,
        lo r * lam ^ deg r ≤ A x r ∧ A x r ≤ hi r * lam ^ deg r := by
    intro x lam hlam hxW hxWc r
    have hsplit : ∏ s, x s ^ N.src r s =
        (∏ s ∈ W, x s ^ N.src r s) * ∏ s ∈ Wᶜ, x s ^ N.src r s :=
      (Finset.prod_mul_prod_compl W _).symm
    have hpw : ∀ d : S → ℝ, ∏ s ∈ W, (lam ^ g s * d s) ^ N.src r s =
        lam ^ deg r * ∏ s ∈ W, d s ^ N.src r s := fun d => by
      rw [Finset.prod_congr rfl fun s _ => by rw [mul_pow, ← pow_mul],
        Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    have hl0 : ∀ s ∈ W, 0 ≤ lam ^ g s * dlo s := fun s hs =>
      (mul_pos (pow_pos hlam _) (hdlo s hs)).le
    have hW1 : ∏ s ∈ W, (lam ^ g s * dlo s) ^ N.src r s ≤ ∏ s ∈ W, x s ^ N.src r s :=
      Finset.prod_le_prod₀ (fun s hs => pow_nonneg (hl0 s hs) _)
        fun s hs => pow_le_pow_left₀ (hl0 s hs) (hxW s hs).1 _
    have hW2 : ∏ s ∈ W, x s ^ N.src r s ≤ ∏ s ∈ W, (lam ^ g s * dhi s) ^ N.src r s :=
      Finset.prod_le_prod₀
        (fun s hs => pow_nonneg ((hl0 s hs).trans (hxW s hs).1) _)
        fun s hs => pow_le_pow_left₀ ((hl0 s hs).trans (hxW s hs).1) (hxW s hs).2 _
    have hC1 : ∏ s ∈ Wᶜ, m ^ N.src r s ≤ ∏ s ∈ Wᶜ, x s ^ N.src r s :=
      Finset.prod_le_prod₀ (fun s _ => pow_nonneg hm.le _)
        fun s hs => pow_le_pow_left₀ hm.le (hxWc s (Finset.mem_compl.1 hs)).1 _
    have hC2 : ∏ s ∈ Wᶜ, x s ^ N.src r s ≤ ∏ s ∈ Wᶜ, M ^ N.src r s :=
      Finset.prod_le_prod₀
        (fun s hs => pow_nonneg (hm.le.trans (hxWc s (Finset.mem_compl.1 hs)).1) _)
        fun s hs => pow_le_pow_left₀ (hm.le.trans (hxWc s (Finset.mem_compl.1 hs)).1)
          (hxWc s (Finset.mem_compl.1 hs)).2 _
    rw [hpw] at hW1 hW2
    have hWn : 0 ≤ lam ^ deg r * ∏ s ∈ W, dlo s ^ N.src r s :=
      mul_nonneg (pow_nonneg hlam.le _) (Finset.prod_nonneg fun s hs => pow_nonneg (hdlo s hs).le _)
    have hCn : 0 ≤ ∏ s ∈ Wᶜ, m ^ N.src r s := Finset.prod_nonneg fun s _ => pow_nonneg hm.le _
    have hXn : 0 ≤ ∏ s ∈ W, x s ^ N.src r s := hWn.trans hW1
    have hYn : 0 ≤ ∏ s ∈ Wᶜ, x s ^ N.src r s := hCn.trans hC1
    have hk0 := (hk r).le
    simp only [A, hsplit, lo, hi]
    constructor
    · have := mul_le_mul hW1 hC1 hCn hXn
      have := mul_le_mul_of_nonneg_left this hk0
      linarith [show k r * (∏ s ∈ W, dlo s ^ N.src r s) * (∏ s ∈ Wᶜ, m ^ N.src r s) *
        lam ^ deg r = k r * ((lam ^ deg r * ∏ s ∈ W, dlo s ^ N.src r s) *
        ∏ s ∈ Wᶜ, m ^ N.src r s) by ring]
    · have := mul_le_mul hW2 hC2 hYn (hXn.trans hW2)
      have := mul_le_mul_of_nonneg_left this hk0
      linarith [show k r * (∏ s ∈ W, dhi s ^ N.src r s) * (∏ s ∈ Wᶜ, M ^ N.src r s) *
        lam ^ deg r = k r * ((lam ^ deg r * ∏ s ∈ W, dhi s ^ N.src r s) *
        ∏ s ∈ Wᶜ, M ^ N.src r s) by ring]
  let E : Finset ρ := univ.filter fun r => ∑ s ∈ W, g s * N.prod r s ≠ deg r
  by_cases hE : E.Nonempty
  swap
  · refine ⟨1, one_pos, fun x lam _ _ _ _ => ?_⟩
    rw [hsumeq x]
    refine le_of_eq (Finset.sum_eq_zero fun r _ => ?_).symm
    have hr : ∑ s ∈ W, g s * N.prod r s = deg r := by
      by_contra hne
      exact hE ⟨r, Finset.mem_filter.2 ⟨Finset.mem_univ r, hne⟩⟩
    rw [hΔ r, hr, sub_self, mul_zero]
  obtain ⟨r₀, hr₀E, hr₀min⟩ := Finset.exists_min_image E deg hE
  set D := deg r₀ with hD
  -- every reaction of minimal weighted degree that changes it increases it
  have hpos : ∀ r ∈ E, deg r = D → deg r < ∑ s ∈ W, g s * N.prod r s := by
    intro r hrE hrD
    have hne : ∑ s ∈ W, g s * N.prod r s ≠ deg r := (Finset.mem_filter.1 hrE).2
    by_contra hle
    have hlt : ∑ s ∈ W, g s * N.prod r s < D := by omega
    obtain ⟨r', hr'D, hr'ne⟩ :=
      exists_reaction_of_reflTransGen_weighted N W g (hwr r) hlt
        (by simp only [hrD, deg] at *; omega)
    have hr'E : r' ∈ E := Finset.mem_filter.2 ⟨Finset.mem_univ r', hr'ne⟩
    exact absurd (hr₀min r' hr'E) (by simp only [deg] at hr'D ⊢; omega)
  let H : ℝ := ∑ r, hi r * |Δ r|
  have hH : 0 ≤ H := Finset.sum_nonneg fun r _ => mul_nonneg (hhi r) (abs_nonneg _)
  refine ⟨min 1 (lo r₀ / (H + 1)), lt_min one_pos (div_pos (hlo r₀) (by linarith)),
    fun x lam hlam hlamδ hxW hxWc => ?_⟩
  have hlam1 : lam ≤ 1 := (hlamδ.trans_le (min_le_left _ _)).le
  have hlamH : lam * H ≤ lo r₀ := by
    have h1 : lam < lo r₀ / (H + 1) := hlamδ.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at h1
    nlinarith
  rw [hsumeq x]
  have hb := hA x lam hlam hxW hxWc
  -- lower bound for the minimal reaction
  have hr₀ : lo r₀ * lam ^ D ≤ A x r₀ * Δ r₀ := by
    have hgt := hpos r₀ hr₀E rfl
    have hΔ1 : 1 ≤ Δ r₀ := by
      rw [hΔ r₀]
      have : ((deg r₀ : ℕ) : ℝ) + 1 ≤ ((∑ s ∈ W, g s * N.prod r₀ s : ℕ) : ℝ) := by
        exact_mod_cast hgt
      linarith
    have hp : 0 ≤ lo r₀ * lam ^ D := mul_nonneg (hlo r₀).le (pow_nonneg hlam.le _)
    have h1 := (hb r₀).1
    nlinarith
  -- lower bound for the other reactions
  have hother : ∀ r, -(hi r * |Δ r|) * lam ^ (D + 1) ≤ A x r * Δ r := by
    intro r
    have hAn : 0 ≤ A x r :=
      (mul_nonneg (hlo r).le (pow_nonneg hlam.le _)).trans (hb r).1
    by_cases hrE : r ∈ E
    · have hDr : D ≤ deg r := hr₀min r hrE
      rcases Nat.eq_or_lt_of_le hDr with hDr | hDr
      · have hgt := hpos r hrE hDr.symm
        have hΔp : 0 ≤ Δ r := by
          rw [hΔ r, sub_nonneg]; exact_mod_cast hgt.le
        have : 0 ≤ A x r * Δ r := mul_nonneg hAn hΔp
        have : 0 ≤ hi r * |Δ r| * lam ^ (D + 1) :=
          mul_nonneg (mul_nonneg (hhi r) (abs_nonneg _)) (pow_nonneg hlam.le _)
        linarith
      · have hpow : lam ^ deg r ≤ lam ^ (D + 1) :=
          pow_le_pow_of_le_one hlam.le hlam1 hDr
        have h1 : -(A x r * |Δ r|) ≤ A x r * Δ r := by
          have := neg_abs_le (Δ r)
          nlinarith
        have h2 : A x r ≤ hi r * lam ^ (D + 1) :=
          (hb r).2.trans (mul_le_mul_of_nonneg_left hpow (hhi r))
        have h3 : A x r * |Δ r| ≤ hi r * lam ^ (D + 1) * |Δ r| :=
          mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
        nlinarith
    · have hr : ∑ s ∈ W, g s * N.prod r s = deg r := by
        by_contra hne
        exact hrE (Finset.mem_filter.2 ⟨Finset.mem_univ r, hne⟩)
      have h0 : Δ r = 0 := by rw [hΔ r, hr, sub_self]
      rw [h0, abs_zero, mul_zero, neg_zero, zero_mul, mul_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have hrest : -(H * lam ^ (D + 1)) ≤ ∑ r ∈ univ.erase r₀, A x r * Δ r := by
    have h1 : ∑ r ∈ univ.erase r₀, -(hi r * |Δ r|) * lam ^ (D + 1) ≤
        ∑ r ∈ univ.erase r₀, A x r * Δ r :=
      Finset.sum_le_sum fun r _ => hother r
    have h2 : ∑ r ∈ univ.erase r₀, hi r * |Δ r| ≤ H :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun r _ _ => mul_nonneg (hhi r) (abs_nonneg _)
    have h3 : ∑ r ∈ univ.erase r₀, -(hi r * |Δ r|) * lam ^ (D + 1) =
        -((∑ r ∈ univ.erase r₀, hi r * |Δ r|) * lam ^ (D + 1)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have h4 : (∑ r ∈ univ.erase r₀, hi r * |Δ r|) * lam ^ (D + 1) ≤ H * lam ^ (D + 1) :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg hlam.le _)
    linarith
  have hfin : H * lam ^ (D + 1) ≤ lo r₀ * lam ^ D := by
    rw [pow_succ]
    have := mul_le_mul_of_nonneg_left hlamH (pow_nonneg hlam.le D)
    nlinarith
  linarith

/-- **Transverse growth near a face, cone form.** For a weakly reversible network with positive
rate constants, let the concentrations on the species of `W` lie between `lam • dlo` and
`lam • dhi` with `dlo > 0` on `W`, and let the other species lie in `[m, M]` with `m > 0`. Then
for all small `lam > 0` the total `W`-mass `∑_{s ∈ W} x_s` does not decrease: the reactions of
smallest `W`-degree that change the `W`-mass all increase it (weak reversibility), and they
dominate, since every monomial of `W`-degree `D` is between two multiples of `lam ^ D`. (The case
`g = 1` of `exists_weighted_sum_massActionField_nonneg_of_bounds`.) -/
theorem exists_sum_massActionField_nonneg_of_bounds (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (W : Finset S)
    {dlo dhi : S → ℝ} (hdlo : ∀ s ∈ W, 0 < dlo s) (hdhi : ∀ s ∈ W, 0 ≤ dhi s)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ δ > 0, ∀ (x : S → ℝ) (lam : ℝ), 0 < lam → lam < δ →
      (∀ s ∈ W, lam * dlo s ≤ x s ∧ x s ≤ lam * dhi s) →
      (∀ s ∉ W, m ≤ x s ∧ x s ≤ M) → 0 ≤ ∑ s ∈ W, N.massActionField k x s := by
  obtain ⟨δ, hδ, h⟩ := exists_weighted_sum_massActionField_nonneg_of_bounds N hwr hk W
    (fun _ => 1) hdlo hdhi hm hmM
  refine ⟨δ, hδ, fun x lam hlam hlt hxW hxWc => ?_⟩
  have := h x lam hlam hlt (fun s hs => by simpa only [pow_one] using hxW s hs) hxWc
  simpa only [Nat.cast_one, one_mul] using this

/-- **Transverse growth near a facet.** For a weakly reversible network with positive rate
constants, let the concentrations on the species of `W` be `lam • d` with `d > 0` on `W`, and
let the other species lie in `[m, M]` with `m > 0`. Then for all small `lam > 0` the total
`W`-mass `∑_{s ∈ W} x_s` does not decrease (`exists_sum_massActionField_nonneg_of_bounds` with
`dlo = dhi = d`). -/
theorem exists_sum_massActionField_nonneg (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (W : Finset S)
    {d : S → ℝ} (hd : ∀ s ∈ W, 0 < d s) {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ δ > 0, ∀ (x : S → ℝ) (lam : ℝ), 0 < lam → lam < δ → (∀ s ∈ W, x s = lam * d s) →
      (∀ s ∉ W, m ≤ x s ∧ x s ≤ M) → 0 ≤ ∑ s ∈ W, N.massActionField k x s := by
  obtain ⟨δ, hδ, h⟩ := exists_sum_massActionField_nonneg_of_bounds N hwr hk W hd
    (fun s hs => (hd s hs).le) hm hmM
  exact ⟨δ, hδ, fun x lam hlam hlt hxW hxWc =>
    h x lam hlam hlt (fun s hs => ⟨(hxW s hs).ge, (hxW s hs).le⟩) hxWc⟩

/-! ### Section 4: Linear algebra of the two cases -/

omit [Fintype S] in
/-- In a subspace of dimension at most two containing a nonzero vector that vanishes on `W`, the
restrictions to `W` of all vectors are proportional to that of any vector `u₀` not vanishing on
`W`. -/
theorem exists_mul_of_finrank_le_two [Finite S] (V : Submodule ℝ (S → ℝ))
    (hdim : Module.finrank ℝ V ≤ 2) (W : Finset S)
    (hker : ∃ v ∈ V, (∀ s ∈ W, v s = 0) ∧ v ≠ 0) {u₀ : S → ℝ} (hu₀ : u₀ ∈ V)
    (hu₀W : ∃ s ∈ W, u₀ s ≠ 0) :
    ∀ w ∈ V, ∃ μ : ℝ, ∀ s ∈ W, w s = μ * u₀ s := by
  classical
  let π : V →ₗ[ℝ] (S → ℝ) :=
    { toFun := fun v s => if s ∈ W then (v : S → ℝ) s else 0
      map_add' := fun v w => by
        funext s; by_cases h : s ∈ W <;> simp [h]
      map_smul' := fun c v => by
        funext s; by_cases h : s ∈ W <;> simp [h] }
  obtain ⟨v, hvV, hvW, hv0⟩ := hker
  have hker' : LinearMap.ker π ≠ ⊥ := by
    intro hbot
    have hmem : (⟨v, hvV⟩ : V) ∈ LinearMap.ker π := by
      rw [LinearMap.mem_ker]
      funext s
      by_cases h : s ∈ W <;> simp [π, h, hvW]
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv0 (congrArg Subtype.val hmem)
  have hk1 : Module.finrank ℝ (LinearMap.ker π) ≠ 0 := fun h =>
    hker' (Submodule.finrank_eq_zero.1 h)
  have hsum := LinearMap.finrank_range_add_finrank_ker π
  have hr1 : Module.finrank ℝ (LinearMap.range π) ≤ 1 := by omega
  obtain ⟨b, hb⟩ := finrank_le_one_iff.1 hr1
  obtain ⟨c₀, hc₀⟩ := hb ⟨π ⟨u₀, hu₀⟩, LinearMap.mem_range_self _ _⟩
  obtain ⟨s₀, hs₀W, hs₀⟩ := hu₀W
  have hc₀ne : c₀ ≠ 0 := by
    rintro rfl
    have := congrArg (fun z : LinearMap.range π => (z : S → ℝ) s₀) hc₀
    simp [π, hs₀W] at this
    exact hs₀ this.symm
  intro w hw
  obtain ⟨c, hc⟩ := hb ⟨π ⟨w, hw⟩, LinearMap.mem_range_self _ _⟩
  refine ⟨c / c₀, fun s hs => ?_⟩
  have h1 := congrArg (fun z : LinearMap.range π => (z : S → ℝ) s) hc
  have h2 := congrArg (fun z : LinearMap.range π => (z : S → ℝ) s) hc₀
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, LinearMap.coe_mk, AddHom.coe_mk, hs,
    ↓reduceIte, π] at h1 h2
  rw [← h1, ← h2]
  field_simp

omit [Fintype S] in
/-- The set where all coordinates outside a finite set `W` exceed `m` is open. -/
theorem isOpen_setOf_forall_notMem_lt [Finite S] (W : Finset S) (m : ℝ) :
    IsOpen {z : S → ℝ | ∀ s ∉ W, m < z s} := by
  classical
  have := Fintype.ofFinite S
  have : {z : S → ℝ | ∀ s ∉ W, m < z s} = ⋂ s ∈ (Wᶜ : Finset S), {z | m < z s} := by
    ext z; simp
  rw [this]
  exact isOpen_biInter_finset fun s _ => isOpen_lt continuous_const (continuous_apply s)

/-- Restriction of a concentration vector to the species of `W`. -/
def restrictTo (W : Finset S) : (S → ℝ) →ₗ[ℝ] (W → ℝ) :=
  LinearMap.funLeft ℝ ℝ (Subtype.val : W → S)

omit [Fintype S] in
/-- If a nonzero vector of `V` vanishes on `W`, restricting `V` to `W` loses a dimension. -/
theorem finrank_map_restrictTo_lt [Finite S] (V : Submodule ℝ (S → ℝ)) (W : Finset S)
    (hker : ∃ v ∈ V, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) :
    Module.finrank ℝ (V.map (restrictTo W)) < Module.finrank ℝ V := by
  obtain ⟨v, hvV, hv0, hvW⟩ := hker
  let f := (restrictTo W).domRestrict V
  have hsum := LinearMap.finrank_range_add_finrank_ker f
  rw [LinearMap.range_domRestrict] at hsum
  have hmem : (⟨v, hvV⟩ : V) ∈ LinearMap.ker f := by
    rw [LinearMap.mem_ker]
    funext s
    simp [f, restrictTo, LinearMap.funLeft, hvW s s.2]
  have hpos : Module.finrank ℝ (LinearMap.ker f) ≠ 0 := by
    intro h
    have hbot := Submodule.finrank_eq_zero.1 h
    rw [hbot, Submodule.mem_bot] at hmem
    exact hv0 (congrArg Subtype.val hmem)
  omega

omit [Fintype S] in
/-- If the restrictions to `W` of the vectors of `V` are not all proportional to one vector,
the restriction of `V` to `W` has dimension at least two. -/
theorem two_le_finrank_map_restrictTo [Finite S] (V : Submodule ℝ (S → ℝ)) (W : Finset S)
    (hnp : ¬ ∃ u₀ : S → ℝ, ∀ w ∈ V, ∃ μ : ℝ, ∀ s ∈ W, w s = μ * u₀ s) :
    2 ≤ Module.finrank ℝ (V.map (restrictTo W)) := by
  classical
  by_contra hlt
  obtain ⟨b, hb⟩ := finrank_le_one_iff.1 (show Module.finrank ℝ (V.map (restrictTo W)) ≤ 1 by
    omega)
  refine hnp ⟨fun s => if h : s ∈ W then (b : W → ℝ) ⟨s, h⟩ else 0, fun w hw => ?_⟩
  obtain ⟨c, hc⟩ := hb ⟨restrictTo W w, Submodule.mem_map_of_mem hw⟩
  refine ⟨c, fun s hs => ?_⟩
  have h := congrArg (fun z : V.map (restrictTo W) => (z : W → ℝ) ⟨s, hs⟩) hc
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at h
  simp only [hs, dite_true]
  rw [h]
  simp [restrictTo, LinearMap.funLeft]

/-! ### Section 4b: Transverse repulsion -/

/-- **Transverse repulsion from the coordinate face `{x_W = 0}`.** In every stoichiometric
compatibility class `p + S` with `p = 0` on `W`, and for all levels `0 < m ≤ M`, there are
`δ, τ > 0` such that along any solution on `[a, b]` in the class, positive, and with the species
off `W` in `(m, M]` and `∑_{s ∈ W} x_s < δ` on `(a, b)`, the transverse mass cannot shrink by
more than the factor `τ`: `τ ∑_{s ∈ W} x_s(a) ≤ ∑_{s ∈ W} x_s(b)`.

When `W` cuts out a codimension-two face (`finrank (S|_W) = 2`), this is the statement of
Pantea (2012), Lemma 6.1, for weakly reversible networks. For a facet it holds with `τ = 1`
(`transverseRepulsive_of_proportional`), and so it does for any face with an interior transverse
cone (`transverseRepulsive_of_cone`). -/
def TransverseRepulsive (N : ReactionNetwork S ρ) (k : ρ → ℝ) (W : Finset S) : Prop :=
  ∀ p : S → ℝ, (∀ s ∈ W, p s = 0) → ∀ m M : ℝ, 0 < m → m ≤ M →
    ∃ δ > 0, ∃ τ > 0, ∀ (x : ℝ → S → ℝ) (a b : ℝ), a ≤ b →
      (∀ t ∈ Icc a b, HasDerivAt x (N.massActionField k (x t)) t) →
      (∀ t ∈ Icc a b, x t - p ∈ N.stoichiometricSubspace) →
      (∀ t ∈ Icc a b, ∀ s, 0 < x t s) →
      (∀ t ∈ Ioo a b, (∀ s ∉ W, m < x t s ∧ x t s ≤ M) ∧ ∑ s ∈ W, x t s < δ) →
      τ * ∑ s ∈ W, x a s ≤ ∑ s ∈ W, x b s

/-- **Facets are transversally repulsive.** For a weakly reversible network with positive rate
constants, if the restrictions to `W` of all stoichiometric vectors are proportional (the face
`{x_W = 0}` has codimension at most one), then the transverse mass `∑_{s ∈ W} x_s` does not
decrease near the face (`τ = 1`), by `exists_sum_massActionField_nonneg`. -/
theorem transverseRepulsive_of_proportional (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {W : Finset S}
    (hW : W.Nonempty)
    (hprop : ∃ u₀ : S → ℝ, ∀ w ∈ N.stoichiometricSubspace, ∃ μ : ℝ, ∀ s ∈ W, w s = μ * u₀ s) :
    TransverseRepulsive N k W := by
  classical
  obtain ⟨u₀, hu₀⟩ := hprop
  obtain ⟨s₁, hs₁⟩ := hW
  intro p hp m M hm hmM
  by_cases hz : ∃ z : S → ℝ, (∀ s, 0 < z s) ∧ z - p ∈ N.stoichiometricSubspace
  swap
  · refine ⟨1, one_pos, 1, one_pos, fun x a b hab _ hV hpos _ => ?_⟩
    exact absurd ⟨x a, hpos a ⟨le_rfl, hab⟩, hV a ⟨le_rfl, hab⟩⟩ hz
  obtain ⟨z, hzpos, hzV⟩ := hz
  have hlz : 0 < ∑ s ∈ W, z s := Finset.sum_pos (fun s _ => hzpos s) ⟨s₁, hs₁⟩
  let d : S → ℝ := fun s => z s / ∑ s' ∈ W, z s'
  have hd : ∀ s ∈ W, 0 < d s := fun s _ => div_pos (hzpos s) hlz
  obtain ⟨μz, hμz⟩ := hu₀ _ hzV
  have hμz' : ∀ s ∈ W, z s = μz * u₀ s := fun s hs => by
    simpa [hp s hs] using hμz s hs
  have hμz0 : μz ≠ 0 := by
    rintro rfl
    have := hμz' s₁ hs₁
    rw [zero_mul] at this
    exact (hzpos s₁).ne' this
  -- every point of the class is `lam • d` on `W`
  have hxd : ∀ w : S → ℝ, w - p ∈ N.stoichiometricSubspace → ∀ s ∈ W,
      w s = (∑ s' ∈ W, w s') * d s := by
    intro w hw
    obtain ⟨μ, hμ⟩ := hu₀ _ hw
    have hμ' : ∀ s ∈ W, w s = (μ / μz) * z s := fun s hs => by
      have h1 := hμ s hs
      simp only [Pi.sub_apply, hp s hs, sub_zero] at h1
      rw [h1, hμz' s hs]
      field_simp
    have hl : ∑ s' ∈ W, w s' = (μ / μz) * ∑ s' ∈ W, z s' := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl hμ'
    intro s hs
    rw [hμ' s hs, hl]
    simp only [d]
    field_simp
  obtain ⟨δ, hδ, hgrow⟩ := exists_sum_massActionField_nonneg N hwr hk W hd hm hmM
  refine ⟨δ, hδ, 1, one_pos, fun x a b hab hx hV hpos hA => ?_⟩
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (fun τ => ∑ s ∈ W, x τ s)
      (∑ s ∈ W, N.massActionField k (x t) s) t := fun t ht =>
    HasDerivAt.fun_sum fun s _ => hasDerivAt_pi.1 (hx t ht) s
  have hmono : MonotoneOn (fun τ => ∑ s ∈ W, x τ s) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have hti := Ioo_subset_Icc_self ht
        rw [(hderiv t hti).deriv]
        exact hgrow (x t) _ (Finset.sum_pos (fun s _ => hpos t hti s) ⟨s₁, hs₁⟩) (hA t ht).2
          (hxd (x t) (hV t hti))
          fun s hs => ⟨((hA t ht).1 s hs).1.le, ((hA t ht).1 s hs).2⟩)
  rw [one_mul]
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-- **Faces with an interior transverse cone are transversally repulsive.** For a weakly
reversible network with positive rate constants, suppose every stoichiometric vector that is
nonnegative on `W` has each of its `W`-coordinates at least `c` times its `W`-mass, for some
`c > 0` (the transverse cone `π_W(S) ∩ ℝ≥0^W` lies, apart from `0`, in the open orthant). Then
the transverse mass `∑_{s ∈ W} x_s` does not decrease near the face (`τ = 1`), in any dimension,
by `exists_sum_massActionField_nonneg_of_bounds`. -/
theorem transverseRepulsive_of_cone (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {W : Finset S}
    (hcone : ∃ c > 0, ∀ w ∈ N.stoichiometricSubspace, (∀ s ∈ W, 0 ≤ w s) →
      ∀ s ∈ W, c * ∑ s' ∈ W, w s' ≤ w s) :
    TransverseRepulsive N k W := by
  classical
  obtain ⟨c, hc, hcw⟩ := hcone
  intro p hp m M hm hmM
  rcases W.eq_empty_or_nonempty with rfl | ⟨s₁, hs₁⟩
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ => by simp⟩
  obtain ⟨δ, hδ, hgrow⟩ := exists_sum_massActionField_nonneg_of_bounds N hwr hk W
    (dlo := fun _ => c) (dhi := fun _ => 1) (fun _ _ => hc) (fun _ _ => zero_le_one) hm hmM
  refine ⟨δ, hδ, 1, one_pos, fun x a b hab hx hV hpos hA => ?_⟩
  have hderiv : ∀ t ∈ Icc a b, HasDerivAt (fun τ => ∑ s ∈ W, x τ s)
      (∑ s ∈ W, N.massActionField k (x t) s) t := fun t ht =>
    HasDerivAt.fun_sum fun s _ => hasDerivAt_pi.1 (hx t ht) s
  have hbounds : ∀ t ∈ Icc a b, ∀ s ∈ W,
      (∑ s' ∈ W, x t s') * c ≤ x t s ∧ x t s ≤ (∑ s' ∈ W, x t s') * 1 := by
    intro t ht s hs
    have hW : ∀ s' ∈ W, (x t - p) s' = x t s' := fun s' hs' => by
      simp [hp s' hs']
    have h1 := hcw _ (hV t ht) (fun s' hs' => by rw [hW s' hs']; exact (hpos t ht s').le) s hs
    rw [Finset.sum_congr rfl hW, hW s hs] at h1
    refine ⟨by linarith, ?_⟩
    rw [mul_one]
    exact Finset.single_le_sum (fun s' _ => (hpos t ht s').le) hs
  have hmono : MonotoneOn (fun τ => ∑ s ∈ W, x τ s) (Icc a b) :=
    monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun t ht => (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        exact (hderiv t (Ioo_subset_Icc_self ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => by
        rw [interior_Icc] at ht
        have hti := Ioo_subset_Icc_self ht
        rw [(hderiv t hti).deriv]
        exact hgrow (x t) _ (Finset.sum_pos (fun s _ => hpos t hti s) ⟨s₁, hs₁⟩) (hA t ht).2
          (hbounds t hti)
          fun s hs => ⟨((hA t ht).1 s hs).1.le, ((hA t ht).1 s hs).2⟩)
  rw [one_mul]
  exact hmono ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab

/-! ### Section 5: No boundary ω-limit points -/

/-- **No boundary ω-limit points, any dimension, from transverse repulsion.** For a
complex-balanced mass-action system with positive rate constants, suppose every coordinate face
`{x_W = 0}` (`W` nonempty) that is not a vertex of the compatibility classes (some nonzero
stoichiometric vector vanishes on `W`) is transversally repulsive. Then every cluster point (as
`t → ∞`) of a forward trajectory starting in the positive orthant is positive. -/
theorem no_boundary_clusterPt_of_transverseRepulsive (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    (hrep : ∀ W : Finset S, W.Nonempty →
      (∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) → TransverseRepulsive N k W)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {y : S → ℝ} (hy : MapClusterPt y atTop x) :
    ∀ s, 0 < y s := by
  classical
  open Domains.Biology.Dynamics.AndersonSingleLinkageGAC in
  obtain ⟨M, hM, hbdd⟩ := bounded_of_isComplexBalanced N hk hcstar hcb hx hx0
  have hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s := fun t ht s => (hbdd t ht s).1
  set V := N.stoichiometricSubspace with hVdef
  let K : Set (S → ℝ) := Icc 0 (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    ⟨fun s => (hpos t ht s).le, fun s => (hbdd t ht s).2⟩
  let Ω : Set (S → ℝ) := {z | MapClusterPt z atTop x}
  have hΩclosed : IsClosed Ω := isClosed_setOfPred_clusterPt
  have hΩK : ∀ z ∈ Ω, z ∈ K := fun z hz => mem_of_mapClusterPt isClosed_Icc hxK hz
  have hΩc : IsCompact Ω := hK.of_isClosed_subset hΩclosed hΩK
  have hΩnn : ∀ z ∈ Ω, ∀ s, 0 ≤ z s := fun z hz s => (hΩK z hz).1 s
  have hVclosed : IsClosed (V : Set (S → ℝ)) := V.isClosed_of_finiteDimensional
  have hxV : ∀ t, 0 ≤ t → x t - x 0 ∈ V := fun t ht => sub_mem_of_solution N k hx ht
  have hΩV : ∀ z ∈ Ω, z - x 0 ∈ V := fun z hz =>
    mem_of_mapClusterPt (F := {z | z - x 0 ∈ V})
      (hVclosed.preimage (continuous_id.sub continuous_const)) hxV hz
  have hanti := N.antitoneOn_pseudoHelmholtz hk hcstar hcb hx hpos
  have hΩG : ∀ z ∈ Ω, ∀ t, 0 ≤ t → pseudoHelmholtz cstar z ≤ pseudoHelmholtz cstar (x t) :=
    fun z hz t ht => pseudoHelmholtz_le_of_mapClusterPt hanti hz ht
  have hfreq : ∀ z ∈ Ω, ∀ U ∈ 𝓝 z, ∃ t, 0 ≤ t ∧ x t ∈ U := fun z hz U hU =>
    ((mapClusterPt_iff_frequently.1 hz U hU).and_eventually (eventually_ge_atTop 0)).exists.imp
      fun t ht => ⟨ht.2, ht.1⟩
  by_contra hbad
  push Not at hbad
  obtain ⟨sb, hsb⟩ := hbad
  -- choose a boundary cluster point with a maximal zero set
  let 𝒲 : Finset (Finset S) := univ.filter fun W => W.Nonempty ∧ ∃ z ∈ Ω, ∀ s, z s = 0 ↔ s ∈ W
  have h𝒲y : univ.filter (fun s => y s = 0) ∈ 𝒲 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨sb, ?_⟩, y, hy, fun s => (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_antisymm hsb (hΩnn y hy sb)
  obtain ⟨W, hW𝒲, hWmax⟩ := Finset.exists_max_image 𝒲 Finset.card ⟨_, h𝒲y⟩
  obtain ⟨hWne, y₀, hy₀Ω, hy₀W⟩ := (Finset.mem_filter.1 hW𝒲).2
  have hmaxC : ∀ z ∈ Ω, (∀ s ∈ W, z s = 0) → ∀ s ∉ W, 0 < z s := by
    intro z hz hzW s hs
    by_contra hle
    have hzs : z s = 0 := le_antisymm (not_lt.1 hle) (hΩnn z hz s)
    let W' : Finset S := univ.filter fun s => z s = 0
    have hW' : W' ∈ 𝒲 := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨s, by simp [W', hzs]⟩, z, hz, fun s => (by simp [W'])⟩
    have hsub : W ⊂ W' := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun s' hs' => by simp [W', hzW s' hs'], ?_⟩
      intro heq
      exact hs (heq ▸ (by simp [W', hzs] : s ∈ W'))
    exact absurd (hWmax W' hW') (not_le.2 (Finset.card_lt_card hsub))
  have hy₀W' : ∀ s ∈ W, y₀ s = 0 := fun s hs => (hy₀W s).2 hs
  obtain ⟨s₁, hs₁⟩ := hWne
  by_cases hinj : ∀ v ∈ V, (∀ s, y₀ s = 0 → v s = 0) → v = 0
  · -- vertex case: the pseudo-Helmholtz function drops strictly near `y₀`
    obtain ⟨ε, hε, hlt⟩ := exists_pseudoHelmholtz_lt V hcstar (hΩnn y₀ hy₀Ω) hinj
    let U : Set (S → ℝ) := ⋂ s, {z | |z s - y₀ s| < ε}
    have hU : U ∈ 𝓝 y₀ := by
      refine (isOpen_iInter_of_finite fun s => isOpen_lt
        ((continuous_apply s).sub continuous_const).abs continuous_const).mem_nhds ?_
      simp [hε]
    obtain ⟨t, ht, hxt⟩ := hfreq y₀ hy₀Ω U hU
    have hmem : x t - y₀ ∈ V := by
      have : x t - y₀ = (x t - x 0) - (y₀ - x 0) := by abel
      rw [this]; exact V.sub_mem (hxV t ht) (hΩV y₀ hy₀Ω)
    have h1 := hlt (x t) hmem (hpos t ht) (fun s => by simpa [U] using Set.mem_iInter.1 hxt s)
      ⟨s₁, hy₀W' s₁ hs₁⟩
    have h2 := hΩG y₀ hy₀Ω t ht
    linarith
  -- otherwise: transverse repulsion from the face `{x_W = 0}`
  push Not at hinj
  obtain ⟨v, hvV, hvW, hv0⟩ := hinj
  have hrepW := hrep W ⟨s₁, hs₁⟩ ⟨v, hvV, hv0, fun s hs => hvW s (hy₀W' s hs)⟩
  let lamf : (S → ℝ) → ℝ := fun z => ∑ s ∈ W, z s
  have hlamf_cont : Continuous lamf := continuous_finsetSum _ fun s _ => continuous_apply s
  have hlam_pos : ∀ t, 0 ≤ t → 0 < lamf (x t) := fun t ht =>
    Finset.sum_pos (fun s _ => hpos t ht s) ⟨s₁, hs₁⟩
  have hxy : ∀ t, 0 ≤ t → x t - y₀ ∈ V := fun t ht => by
    have : x t - y₀ = (x t - x 0) - (y₀ - x 0) := by abel
    rw [this]; exact V.sub_mem (hxV t ht) (hΩV y₀ hy₀Ω)
  -- the face part `C` of `Ω` stays a positive distance from the other coordinate hyperplanes
  let C : Set (S → ℝ) := Ω ∩ {z | ∀ s ∈ W, z s = 0}
  have hCclosed : IsClosed {z : S → ℝ | ∀ s ∈ W, z s = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun s _ => isClosed_eq (continuous_apply s) continuous_const
  have hCc : IsCompact C := hΩc.inter_right hCclosed
  have hCne : C.Nonempty := ⟨y₀, hy₀Ω, hy₀W'⟩
  have hmin : ∀ s, ∃ z ∈ C, IsMinOn (fun z : S → ℝ => z s) C z := fun s =>
    hCc.exists_isMinOn hCne (continuous_apply s).continuousOn
  choose zmin hzminC hzmin using hmin
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_le_forall
    (fun s => if s ∈ W then 1 else zmin s s) (fun s => by
      by_cases hs : s ∈ W
      · simp [hs]
      · simp only [hs, ite_false]
        exact hmaxC _ (hzminC s).1 (hzminC s).2 s hs)
  let m : ℝ := min (m₀ / 2) M
  have hm : 0 < m := lt_min (half_pos hm₀) hM
  have hmC : ∀ z ∈ C, ∀ s ∉ W, m < z s := by
    intro z hz s hs
    have h1 := hm₀le s
    simp only [hs, ite_false] at h1
    have h2 : zmin s s ≤ z s := hzmin s hz
    have : m ≤ m₀ / 2 := min_le_left _ _
    linarith
  obtain ⟨δ, hδ, τ₀, hτ₀, hrepx⟩ := hrepW y₀ hy₀W' m M hm (min_le_right _ _)
  set τ : ℝ := min τ₀ 1 with hτdef
  have hτ : 0 < τ := lt_min hτ₀ one_pos
  -- the transverse mass `lamf ∘ x` shrinks at most by the factor `τ` while in `A`
  let A : Set (S → ℝ) := {z | ∀ s ∉ W, m < z s} ∩ {z | lamf z < δ}
  have hAopen : IsOpen A := by
    exact (isOpen_setOf_forall_notMem_lt W m).inter (isOpen_lt hlamf_cont continuous_const)
  have hxcont : ContinuousOn x (Ici 0) := fun t ht =>
    (hx t ht).continuousAt.continuousWithinAt
  -- exits: the trajectory leaves `A` through `{x_s ≤ m}` with arbitrarily small `lamf`
  have hexit : ∀ T, 0 ≤ T → ∀ ε > 0, ∃ u, T ≤ u ∧ lamf (x u) < ε ∧ ∃ s ∉ W, x u s ≤ m := by
    intro T hT ε hε
    obtain ⟨σ, hσ, hσmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT)
      (hlamf_cont.comp_continuousOn (hxcont.mono fun u (hu : u ∈ Icc 0 T) => (hu.1 : (0 : ℝ) ≤ u)))
    have hσpos : 0 < lamf (x σ) := hlam_pos σ hσ.1
    let ε'' := min ε (min (lamf (x σ)) δ)
    have hε'' : 0 < ε'' := lt_min hε (lt_min hσpos hδ)
    let ε' := τ * ε''
    have hε' : 0 < ε' := mul_pos hτ hε''
    have hε''σ : ε'' ≤ lamf (x σ) := (min_le_right _ _).trans (min_le_left _ _)
    let U : Set (S → ℝ) := {z | lamf z < ε'} ∩ {z | ∀ s ∉ W, m < z s}
    have hU : U ∈ 𝓝 y₀ := by
      refine ((isOpen_lt hlamf_cont continuous_const).inter
        (isOpen_setOf_forall_notMem_lt W m)).mem_nhds ?_
      · refine ⟨?_, hmC y₀ ⟨hy₀Ω, hy₀W'⟩⟩
        change lamf y₀ < ε'
        simp only [lamf, Finset.sum_eq_zero hy₀W']
        exact hε'
    obtain ⟨t, htT, hxt⟩ : ∃ t, T ≤ t ∧ x t ∈ U := by
      have := ((mapClusterPt_iff_frequently.1 hy₀Ω U hU).and_eventually
        (eventually_ge_atTop T)).exists
      exact this.imp fun t ht => ⟨ht.2, ht.1⟩
    have ht0 : 0 ≤ t := hT.trans htT
    have hxt' : lamf (x t) < τ * ε'' := hxt.1
    let B : Set ℝ := Icc 0 t ∩ {u | x u ∉ A}
    have hBc : IsCompact B := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact (hxcont.mono fun u (hu : u ∈ Icc 0 t) => (hu.1 : (0 : ℝ) ≤ u))
        |>.preimage_isClosed_of_isClosed isClosed_Icc hAopen.isClosed_compl
    have hmono : ∀ a, 0 ≤ a → a ≤ t → (∀ u, a < u → u < t → x u ∈ A) →
        τ * lamf (x a) ≤ lamf (x t) := by
      intro a ha hat hA
      have h := hrepx x a t hat (fun u hu => hx u (ha.trans hu.1))
        (fun u hu => hxy u (ha.trans hu.1)) (fun u hu => hpos u (ha.trans hu.1))
        fun u hu => ⟨fun s hs => ⟨(hA u hu.1 hu.2).1 s hs, (hbdd u (ha.trans hu.1.le) s).2⟩,
          (hA u hu.1 hu.2).2⟩
      have h' : τ * lamf (x a) ≤ τ₀ * lamf (x a) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hlam_pos a ha).le
      exact h'.trans h
    have hBne : B.Nonempty := by
      by_contra hB
      have hall : ∀ u, 0 < u → u < t → x u ∈ A := fun u hu0 hut => by
        by_contra hu
        exact hB ⟨u, ⟨hu0.le, hut.le⟩, hu⟩
      have h1 := hmono 0 le_rfl ht0 hall
      have h2 : lamf (x σ) ≤ lamf (x 0) := hσmin (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
      have h4 : τ * ε'' ≤ τ * lamf (x σ) := mul_le_mul_of_nonneg_left hε''σ hτ.le
      have h5 : τ * lamf (x σ) ≤ τ * lamf (x 0) := mul_le_mul_of_nonneg_left h2 hτ.le
      linarith
    obtain ⟨u, hu, humax⟩ := hBc.exists_isMaxOn hBne continuousOn_id
    have hu0 : 0 ≤ u := hu.1.1
    have hlu : τ * lamf (x u) ≤ lamf (x t) := hmono u hu0 hu.1.2 fun w huw hwt => by
      by_contra hw
      have hwu : w ≤ u := humax ⟨⟨hu0.trans huw.le, hwt.le⟩, hw⟩
      exact absurd hwu (not_le.2 huw)
    have hlu' : lamf (x u) < ε'' := lt_of_mul_lt_mul_left (hlu.trans_lt hxt') hτ.le
    refine ⟨u, ?_, hlu'.trans_le (min_le_left _ _), ?_⟩
    · by_contra huT
      have h1 : lamf (x σ) ≤ lamf (x u) := hσmin ⟨hu0, (not_le.1 huT).le⟩
      linarith
    · by_contra hall
      push Not at hall
      exact hu.2 ⟨hall, hlu'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- compactness: an ω-limit point in `C` with a coordinate `≤ m`
  let F : ℝ → Set (S → ℝ) := fun ε => {z | lamf z ≤ ε} ∩ {z | ∃ s ∉ W, z s ≤ m}
  have hFclosed : ∀ ε, IsClosed (F ε) := fun ε => by
    refine IsClosed.inter (isClosed_le hlamf_cont continuous_const) ?_
    have : {z : S → ℝ | ∃ s ∉ W, z s ≤ m} = ⋃ s ∈ (Wᶜ : Finset S), {z | z s ≤ m} := by
      ext z; simp
    rw [this]
    exact isClosed_biUnion_finset fun s _ => isClosed_le (continuous_apply s) continuous_const
  have hclF : ∀ ε > 0, ∃ z ∈ F ε, z ∈ Ω := fun ε hε => by
    obtain ⟨z, hzF, hz⟩ := exists_mapClusterPt_mem hK (hFclosed ε) hxK
      (Filter.frequently_atTop.2 fun a => by
        obtain ⟨u, hu, hlu, hsu⟩ := hexit (max a 0) (le_max_right _ _) ε hε
        exact ⟨u, (le_max_left _ _).trans hu, hlu.le, hsu⟩)
    exact ⟨z, hzF, hz⟩
  let K' : Set (S → ℝ) := Ω ∩ {z | ∃ s ∉ W, z s ≤ m}
  have hK'c : IsCompact K' := hΩc.inter_right (by
    have : {z : S → ℝ | ∃ s ∉ W, z s ≤ m} = ⋃ s ∈ (Wᶜ : Finset S), {z | z s ≤ m} := by
      ext z; simp
    rw [this]
    exact isClosed_biUnion_finset fun s _ => isClosed_le (continuous_apply s) continuous_const)
  obtain ⟨z₁, hz₁F, hz₁Ω⟩ := hclF 1 one_pos
  obtain ⟨z₂, hz₂, hz₂min⟩ := hK'c.exists_isMinOn ⟨z₁, hz₁Ω, hz₁F.2⟩ hlamf_cont.continuousOn
  have hlam_K' : ∀ z ∈ K', 0 < lamf z := by
    intro z hz
    by_contra hle
    have hzW : ∀ s ∈ W, z s = 0 := by
      have hsum0 : lamf z = 0 :=
        le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun s _ => hΩnn z hz.1 s)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hΩnn z hz.1 s).1 hsum0
    obtain ⟨s, hs, hsm⟩ := hz.2
    exact absurd hsm (not_le.2 (hmC z ⟨hz.1, hzW⟩ s hs))
  have hε₀ := hlam_K' z₂ hz₂
  obtain ⟨z₃, hz₃F, hz₃Ω⟩ := hclF (lamf z₂ / 2) (half_pos hε₀)
  have h1 : lamf z₂ ≤ lamf z₃ := hz₂min ⟨hz₃Ω, hz₃F.2⟩
  have h2 : lamf z₃ ≤ lamf z₂ / 2 := hz₃F.1
  linarith

/-- **No boundary ω-limit points (stoichiometric dimension `≤ 2`).** For a complex-balanced
mass-action system with positive rate constants whose stoichiometric subspace has dimension at
most two, with any number of linkage classes, every cluster point (as `t → ∞`) of a forward
trajectory starting in the positive orthant is positive. Every non-vertex face is a facet here,
and facets are transversally repulsive. -/
theorem no_boundary_clusterPt_of_finrank_le_two (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 2)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {y : S → ℝ} (hy : MapClusterPt y atTop x) :
    ∀ s, 0 < y s := by
  open Domains.Biology.Dynamics.AndersonSingleLinkageGAC in
  have hwr := isWeaklyReversible_of_isComplexBalanced N hk hcstar hcb
  refine no_boundary_clusterPt_of_transverseRepulsive N hk hcstar hcb
    (fun W hW hker => transverseRepulsive_of_proportional N hwr hk hW ?_) hx hx0 hy
  by_contra hnp
  have h1 := two_le_finrank_map_restrictTo _ W hnp
  have h2 := finrank_map_restrictTo_lt _ W hker
  omega

/-- **Persistence from the absence of boundary ω-limit points.** A forward trajectory of a
complex-balanced mass-action system with positive rate constants, starting in the positive
orthant, all of whose cluster points are positive, stays uniformly away from the boundary of the
orthant. -/
theorem persistent_of_forall_clusterPt_pos (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) (hnb : ∀ y, MapClusterPt y atTop x → ∀ s, 0 < y s) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s := by
  classical
  open Domains.Biology.Dynamics.AndersonSingleLinkageGAC in
  obtain ⟨M, hM, hbdd⟩ := bounded_of_isComplexBalanced N hk hcstar hcb hx hx0
  have hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s := fun t ht s => (hbdd t ht s).1
  let K : Set (S → ℝ) := Icc 0 (fun _ => M)
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    ⟨fun s => (hpos t ht s).le, fun s => (hbdd t ht s).2⟩
  let Ω : Set (S → ℝ) := {z | MapClusterPt z atTop x}
  have hΩc : IsCompact Ω := isCompact_Icc.of_isClosed_subset isClosed_setOfPred_clusterPt
    fun z hz => mem_of_mapClusterPt isClosed_Icc hxK hz
  have hΩpos : ∀ z ∈ Ω, ∀ s, 0 < z s := fun z hz => hnb z hz
  -- a uniform positive lower bound on `Ω`
  obtain ⟨δ₁, hδ₁, hδ₁Ω⟩ : ∃ δ₁ > 0, ∀ z ∈ Ω, ∀ s, δ₁ < z s := by
    rcases Ω.eq_empty_or_nonempty with hΩ | hΩ
    · exact ⟨1, one_pos, fun z hz => by simp [hΩ] at hz⟩
    have hmin : ∀ s, ∃ z ∈ Ω, IsMinOn (fun z : S → ℝ => z s) Ω z := fun s =>
      hΩc.exists_isMinOn hΩ (continuous_apply s).continuousOn
    choose zmin hzminΩ hzmin using hmin
    obtain ⟨ε, hε, hεle⟩ := exists_pos_le_forall (fun s => zmin s s)
      fun s => hΩpos _ (hzminΩ s) s
    refine ⟨ε / 2, half_pos hε, fun z hz s => ?_⟩
    have h1 : zmin s s ≤ z s := hzmin s hz
    linarith [hεle s]
  -- eventually the trajectory stays above `δ₁`
  obtain ⟨T, hT⟩ : ∃ T, ∀ t, T ≤ t → ∀ s, δ₁ < x t s := by
    by_contra hcon
    push Not at hcon
    have hF : IsClosed {z : S → ℝ | ∃ s, z s ≤ δ₁} := by
      have : {z : S → ℝ | ∃ s, z s ≤ δ₁} = ⋃ s, {z | z s ≤ δ₁} := by ext z; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun s => isClosed_le (continuous_apply s) continuous_const
    obtain ⟨z, hzF, hz⟩ := exists_mapClusterPt_mem isCompact_Icc hF hxK
      (Filter.frequently_atTop.2 fun a => hcon a)
    obtain ⟨s, hs⟩ := hzF
    exact absurd hs (not_le.2 (hδ₁Ω z hz s))
  -- on the compact interval `[0, max T 0]` the trajectory is positive
  have hxcont : ∀ s, ContinuousOn (fun t => x t s) (Icc 0 (max T 0)) := fun s t ht =>
    (hasDerivAt_pi.mp (hx t ht.1) s).continuousAt.continuousWithinAt
  have hmin : ∀ s, ∃ τ ∈ Icc 0 (max T 0), IsMinOn (fun t => x t s) (Icc 0 (max T 0)) τ :=
    fun s => isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_right _ _)) (hxcont s)
  choose τ hτ hτmin using hmin
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := exists_pos_le_forall (fun s => x (τ s) s)
    fun s => hpos _ (hτ s).1 s
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht s => ?_⟩
  by_cases htT : T ≤ t
  · exact (min_le_left _ _).trans (hT t htT s).le
  · have h1 : x (τ s) s ≤ x t s := hτmin s ⟨ht, (not_le.1 htT).le.trans (le_max_left _ _)⟩
    exact (min_le_right _ _).trans ((hδ₂le s).trans h1)

/-- **Persistence (stoichiometric dimension `≤ 2`, any number of linkage classes).** A forward
trajectory of a complex-balanced mass-action system with positive rate constants, starting in
the positive orthant, stays uniformly away from the boundary of the orthant. -/
theorem persistent_of_finrank_le_two (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 2)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s :=
  persistent_of_forall_clusterPt_pos N hk hcstar hcb hx hx0
    fun _ hy => no_boundary_clusterPt_of_finrank_le_two N hdim hk hcstar hcb hx hx0 hy

/-! ### Section 6: The Global Attractor Conjecture from persistence -/

/-- Shifted Horn–Jackson energy `E(a, z) = G(a, z) - G(a, a) ≥ 0`. -/
private noncomputable def energy {S : Type*} [Fintype S] (a z : S → ℝ) : ℝ :=
  pseudoHelmholtz a z - pseudoHelmholtz a a

private theorem energy_eq_sum {S : Type*} [Fintype S] (a z : S → ℝ) :
    energy a z = ∑ s, (z s * (Real.log (z s) - Real.log (a s) - 1) + a s) := by
  simp only [energy, pseudoHelmholtz, sub_self, zero_sub, mul_neg, mul_one,
    Finset.sum_neg_distrib, sub_neg_eq_add, Finset.sum_add_distrib]

private theorem scalar_energy_nonneg {a z : ℝ} (ha : 0 < a) (hz : 0 < z) :
    0 ≤ z * (Real.log z - Real.log a - 1) + a := by
  have h := Real.self_sub_one_le_mul_log (x := z / a) (by positivity)
  rw [Real.log_div hz.ne' ha.ne'] at h
  have hm := mul_le_mul_of_nonneg_left h ha.le
  field_simp at hm
  nlinarith

private theorem energy_nonneg {S : Type*} [Fintype S] {a z : S → ℝ}
    (ha : ∀ s, 0 < a s) (hz : ∀ s, 0 < z s) : 0 ≤ energy a z := by
  rw [energy_eq_sum]
  exact Finset.sum_nonneg fun s _ => scalar_energy_nonneg (ha s) (hz s)

private theorem helmholtzRate_continuousAt {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (k : ρ → ℝ) (a : S → ℝ) {z : S → ℝ}
    (hz : ∀ s, 0 < z s) : ContinuousAt (N.helmholtzRate k a) z := by
  have hc (s : S) : ContinuousAt (fun w : S → ℝ => w s) z := (continuous_apply s).continuousAt
  have hf (s : S) : ContinuousAt (fun w : S → ℝ => N.massActionField k w s) z :=
    (continuous_apply s).continuousAt.comp (N.massActionField_contDiff k).continuous.continuousAt
  exact tendsto_finsetSum univ fun s _ =>
    (((hc s).log (hz s).ne').sub continuousAt_const).mul (hf s)

/-- Uniform strict negative upper bound on `helmholtzRate` on a compact positive box minus an
open ball around the unique positive equilibrium in the compatibility class. -/
private theorem uniform_dissipation_box {S ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {a : S → ℝ} (ha : ∀ s, 0 < a s) (hcb : N.IsComplexBalanced k a)
    (heq : N.massActionField k a = 0) {δ M η : ℝ} (hδ : 0 < δ) (hη : 0 < η) :
    ∃ d > 0, ∀ z : S → ℝ, (∀ s, δ ≤ z s ∧ z s ≤ M) →
      z - a ∈ N.stoichiometricSubspace → η ≤ ‖z - a‖ →
      N.helmholtzRate k a z ≤ -d := by
  classical
  let K := Icc (fun _ : S => δ) (fun _ : S => M) ∩
    (fun z : S → ℝ => z - a) ⁻¹' (N.stoichiometricSubspace : Set (S → ℝ)) ∩
    (fun z : S → ℝ => ‖z - a‖) ⁻¹' Ici η
  have hclosedW : IsClosed (N.stoichiometricSubspace : Set (S → ℝ)) :=
    N.stoichiometricSubspace.isClosed_of_finiteDimensional
  have hK : IsCompact K :=
    (isCompact_Icc.inter_right (hclosedW.preimage (continuous_id.sub continuous_const))).inter_right
      (isClosed_Ici.preimage (continuous_id.sub continuous_const).norm)
  have hpos : ∀ z ∈ K, ∀ s, 0 < z s := fun z hz s => hδ.trans_le (hz.1.1.1 s)
  have hlt : ∀ z ∈ K, N.helmholtzRate k a z < 0 := by
    intro z hz
    have hzp := hpos z hz
    have hne : z ≠ a := by
      intro h; subst z
      have h1 : η ≤ ‖a - a‖ := hz.2
      simp only [sub_self, norm_zero] at h1
      linarith
    have hnot : N.helmholtzRate k a z ≠ 0 := by
      intro h0
      have hzeq := (N.helmholtzRate_eq_zero_iff hk ha hcb hzp).mp h0
      have huniq := N.existsUnique_equilibrium_of_isComplexBalanced hk ha hcb ha
      exact hne (huniq.unique ⟨hzp, hz.1.2, hzeq⟩ ⟨ha, by simp, heq⟩)
    exact lt_of_le_of_ne (N.helmholtzRate_nonpos hk ha hcb hzp) hnot
  by_cases hn : K.Nonempty
  · obtain ⟨z, hz, hm⟩ := hK.exists_isMinOn hn
      (fun z hz => (helmholtzRate_continuousAt N k a (hpos z hz)).neg.continuousWithinAt)
    refine ⟨-N.helmholtzRate k a z, by linarith [hlt z hz], fun w hwbox hwW hwn => ?_⟩
    have hw : w ∈ K := ⟨⟨⟨fun s => (hwbox s).1, fun s => (hwbox s).2⟩, hwW⟩, hwn⟩
    have hm' : -N.helmholtzRate k a z ≤ -N.helmholtzRate k a w := hm hw
    linarith
  · exact ⟨1, one_pos, fun z hzbox hzW hzn => False.elim
      (hn ⟨z, ⟨⟨⟨fun s => (hzbox s).1, fun s => (hzbox s).2⟩, hzW⟩, hzn⟩⟩)⟩

/-- **Persistence implies convergence.** For a complex-balanced mass-action system with positive
rate constants, a forward trajectory starting in the positive orthant that stays uniformly away
from the boundary converges to the positive equilibrium of its stoichiometric compatibility
class. -/
theorem tendsto_equilibrium_of_persistent (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) (hpers₀ : ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s)
    {ceq : S → ℝ} (hceq : ∀ s, 0 < ceq s)
    (hclass : ceq - x 0 ∈ N.stoichiometricSubspace) (heq : N.massActionField k ceq = 0) :
    Tendsto x atTop (𝓝 ceq) := by
  have hcbEq : N.IsComplexBalanced k ceq :=
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq heq
  open Domains.Biology.Dynamics.AndersonSingleLinkageGAC in
  obtain ⟨M, -, hbdd⟩ := bounded_of_isComplexBalanced N hk hceq hcbEq hx hx0
  obtain ⟨δ, hδ, hpers⟩ := hpers₀
  have hbox : ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s ∧ x t s ≤ M :=
    fun t ht s => ⟨hpers t ht s, (hbdd t ht s).2⟩
  have hclasses : ∀ t, 0 ≤ t → x t - ceq ∈ N.stoichiometricSubspace := fun t ht => by
    have h1 := sub_mem_of_solution N k hx ht
    have h2 : x t - ceq = (x t - x 0) - (ceq - x 0) := by abel
    rw [h2]
    exact N.stoichiometricSubspace.sub_mem h1 hclass
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  obtain ⟨η, hη, hstable⟩ :=
    Domains.Biology.Dynamics.ComplexBalancedStability.stable_all_classes N hk hceq hcbEq hε
  obtain ⟨d, hd, hbound⟩ := uniform_dissipation_box N hk hceq hcbEq heq hδ hη
  have hentry : ∃ u, 0 ≤ u ∧ ‖x u - ceq‖ < η := by
    by_contra hbad
    have hfar : ∀ t, 0 ≤ t → η ≤ ‖x t - ceq‖ := by
      simpa only [not_exists, not_and, not_lt] using hbad
    let T : ℝ := (energy ceq (x 0) + 1) / d
    have hT : 0 ≤ T := by
      have hE0 := energy_nonneg hceq hx0
      dsimp [T]; positivity
    have hder : ∀ t, 0 ≤ t →
        HasDerivAt (fun v => energy ceq (x v) + d * v) (N.helmholtzRate k ceq (x t) + d) t :=
      fun t ht => ((N.hasDerivAt_pseudoHelmholtz ceq (hx t ht)
        (fun s => (hbdd t ht s).1)).sub_const _).add (hasDerivAt_const_mul d)
    have hmono : AntitoneOn (fun t => energy ceq (x t) + d * t) (Icc 0 T) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun t ht => (hder t ht.1).continuousAt.continuousWithinAt)
      · exact fun t ht => (hder t (interior_subset ht).1).differentiableAt.differentiableWithinAt
      · intro t ht
        have ht0 : 0 ≤ t := (interior_subset ht).1
        rw [(hder t ht0).deriv]
        have := hbound (x t) (hbox t ht0) (hclasses t ht0) (hfar t ht0)
        linarith
    have hle := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
    have hnn := energy_nonneg hceq (fun s => (hbdd T hT s).1)
    have hmul : d * T = energy ceq (x 0) + 1 := by dsimp [T]; field_simp [hd.ne']
    change energy ceq (x T) + d * T ≤ energy ceq (x 0) + d * 0 at hle
    rw [hmul, mul_zero, add_zero] at hle
    linarith
  obtain ⟨u, hu, hu_near⟩ := hentry
  let y : ℝ → S → ℝ := fun t => x (t + u)
  have hy : ∀ t, 0 ≤ t → HasDerivAt y (N.massActionField k (y t)) t := fun t ht => by
    have h := (hx (t + u) (by linarith)).scomp t ((hasDerivAt_id t).add_const u)
    simpa [y, Function.comp_def] using h
  have hy0 : ‖y 0 - ceq‖ < η := by simpa [y] using hu_near
  refine ⟨u, fun t ht => ?_⟩
  have hnorm := hstable y hy hy0 (t - u) (by linarith)
  simpa [y, sub_add_cancel, dist_eq_norm] using hnorm

/-- **Global Attractor Conjecture, stoichiometric dimension `≤ 2` (Anderson–Shiu 2010).**
For a complex-balanced mass-action system with positive rate constants whose stoichiometric
subspace has dimension at most two (any number of linkage classes), every forward trajectory
starting in the positive orthant converges to the positive equilibrium of its stoichiometric
compatibility class. -/
theorem tendsto_equilibrium_of_finrank_le_two (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 2)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s)
    {ceq : S → ℝ} (hceq : ∀ s, 0 < ceq s)
    (hclass : ceq - x 0 ∈ N.stoichiometricSubspace) (heq : N.massActionField k ceq = 0) :
    Tendsto x atTop (𝓝 ceq) :=
  tendsto_equilibrium_of_persistent N hk hcstar hcb hx hx0
    (persistent_of_finrank_le_two N hdim hk hcstar hcb hx hx0) hceq hclass heq

/-- **Global Attractor Conjecture in dimension `≤ 2` (existence, uniqueness, attraction).**
For a complex-balanced mass-action system with positive rate constants whose stoichiometric
subspace has dimension at most two, every positive stoichiometric compatibility class contains
a unique positive equilibrium, it is complex balanced, and it attracts every forward trajectory
starting in that class. -/
theorem globalAttractor_of_finrank_le_two (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 2)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! ceq : S → ℝ, (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k ceq = 0 ∧ N.IsComplexBalanced k ceq ∧
      ∀ x : ℝ → S → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) →
        Tendsto x atTop (𝓝 ceq) := by
  obtain ⟨ceq, ⟨hceq, hclass, heq⟩, huniq⟩ :=
    N.existsUnique_equilibrium_of_isComplexBalanced hk hcstar hcb hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq,
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq heq,
    fun x hx0 hx => tendsto_equilibrium_of_finrank_le_two N hdim hk hcstar hcb hx
      (hx0 ▸ hx₀) hceq (hx0 ▸ hclass) heq⟩,
    fun y ⟨hy, hyClass, hyEq, _, _⟩ => huniq y ⟨hy, hyClass, hyEq⟩⟩

/-! ### Section 7: Dimension three, from edge repulsion (Pantea 2012, Lemma 6.1) -/

/-- The transverse cone of `W` is **interior**: for some `c > 0`, every stoichiometric vector that
is nonnegative on `W` has each of its `W`-coordinates at least `c` times its `W`-mass, i.e. the
cone `π_W(S) ∩ ℝ≥0^W` lies, apart from `0`, in the open orthant. Such faces are transversally
repulsive for weakly reversible networks (`transverseRepulsive_of_cone`). -/
def InteriorCone (N : ReactionNetwork S ρ) (W : Finset S) : Prop :=
  ∃ c > 0, ∀ w ∈ N.stoichiometricSubspace, (∀ s ∈ W, 0 ≤ w s) →
    ∀ s ∈ W, c * ∑ s' ∈ W, w s' ≤ w s

/-- **Edge repulsion, boundary-cone edges** (the remaining case of Pantea 2012, Lemma 6.1):
every coordinate face `{x_W = 0}` of codimension two in the compatibility classes (the
restriction of the stoichiometric subspace to `W` has dimension two) whose transverse cone is
not interior (`InteriorCone`: an edge of the cone lies in a coordinate face of `ℝ≥0^W`) is
transversally repulsive. Edges with an interior cone are repulsive for every weakly reversible
network (`transverseRepulsive_of_cone`). Pantea proves the boundary-cone case by reducing the
dynamics near the face to a two-dimensional `κ`-variable system on the species of `W`; here it is
proved for every weakly reversible network by a different route
(`edgeRepulsion_of_isWeaklyReversible`, Section 11). -/
def EdgeRepulsion (N : ReactionNetwork S ρ) (k : ρ → ℝ) : Prop :=
  ∀ W : Finset S, Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) = 2 →
    ¬ InteriorCone N W → TransverseRepulsive N k W

/-- In stoichiometric dimension `≤ 3`, every non-vertex coordinate face is a facet or an edge, so
weak reversibility and edge repulsion make all of them transversally repulsive (facets by
`transverseRepulsive_of_proportional`, interior-cone edges by `transverseRepulsive_of_cone`). -/
theorem transverseRepulsive_of_finrank_le_three (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 3) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (hedge : EdgeRepulsion N k) {W : Finset S}
    (hW : W.Nonempty) (hker : ∃ v ∈ N.stoichiometricSubspace, v ≠ 0 ∧ ∀ s ∈ W, v s = 0) :
    TransverseRepulsive N k W := by
  by_cases hprop : ∃ u₀ : S → ℝ, ∀ w ∈ N.stoichiometricSubspace, ∃ μ : ℝ, ∀ s ∈ W,
      w s = μ * u₀ s
  · exact transverseRepulsive_of_proportional N hwr hk hW hprop
  · by_cases hcone : InteriorCone N W
    · exact transverseRepulsive_of_cone N hwr hk hcone
    refine hedge W ?_ hcone
    have h1 := two_le_finrank_map_restrictTo _ W hprop
    have h2 := finrank_map_restrictTo_lt _ W hker
    omega

/-- **No boundary ω-limit points (stoichiometric dimension `≤ 3`), from edge repulsion.** -/
theorem no_boundary_clusterPt_of_finrank_le_three (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 3)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (hedge : EdgeRepulsion N k)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {y : S → ℝ} (hy : MapClusterPt y atTop x) :
    ∀ s, 0 < y s := by
  open Domains.Biology.Dynamics.AndersonSingleLinkageGAC in
  have hwr := isWeaklyReversible_of_isComplexBalanced N hk hcstar hcb
  exact no_boundary_clusterPt_of_transverseRepulsive N hk hcstar hcb
    (fun _ hW hker => transverseRepulsive_of_finrank_le_three N hdim hwr hk hedge hW hker)
    hx hx0 hy

/-- **Persistence (stoichiometric dimension `≤ 3`), from edge repulsion.** -/
theorem persistent_of_finrank_le_three (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 3)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (hedge : EdgeRepulsion N k)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s :=
  persistent_of_forall_clusterPt_pos N hk hcstar hcb hx hx0
    fun _ hy => no_boundary_clusterPt_of_finrank_le_three N hdim hk hedge hcstar hcb hx hx0 hy

/-- **Global Attractor Conjecture, stoichiometric dimension `≤ 3` (Pantea 2012, Theorem 6.3),
from edge repulsion.** For a complex-balanced mass-action system with positive rate constants
whose stoichiometric subspace has dimension at most three (any number of species and linkage
classes) and whose boundary-cone codimension-two faces are transversally repulsive
(`EdgeRepulsion`, the remaining case of Pantea's Lemma 6.1), every forward trajectory starting
in the positive orthant converges to the positive equilibrium of its stoichiometric
compatibility class. -/
theorem tendsto_equilibrium_of_finrank_le_three (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 3)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (hedge : EdgeRepulsion N k)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s)
    {ceq : S → ℝ} (hceq : ∀ s, 0 < ceq s)
    (hclass : ceq - x 0 ∈ N.stoichiometricSubspace) (heq : N.massActionField k ceq = 0) :
    Tendsto x atTop (𝓝 ceq) :=
  tendsto_equilibrium_of_persistent N hk hcstar hcb hx hx0
    (persistent_of_finrank_le_three N hdim hk hedge hcstar hcb hx hx0) hceq hclass heq


/-! ### Section 8: Tools for boundary-cone edges (tropical gluing)

Near a boundary-cone edge the transverse coordinates scale like `λ ^ e_s` with real exponents
`e` that move with the state (the direction of the trajectory in the log-log picture), so a single
weighted mass `∑_{s ∈ W} g_s x_s` is nondecreasing only on a sector of directions. The pieces
below are the tools of the planned gluing: a real-exponent dominance
lemma (`sum_weighted_massActionField_nonneg_of_dominant`), the real-weight version of the
weak-reversibility path argument (`wΔ_pos_of_min`), and a minimum-of-Lyapunov-functions lemma
(`le_of_min_family`) that glues sector-wise functionals without any smoothing. -/

/-- The `g`-weighted `W`-degree of a complex. -/
def cdeg (W : Finset S) (g : S → ℝ) (y : S → ℕ) : ℝ := ∑ s ∈ W, g s * y s

/-- The change of the `g`-weighted `W`-degree along reaction `r`. -/
def wΔ (N : ReactionNetwork S ρ) (W : Finset S) (g : S → ℝ) (r : ρ) : ℝ :=
  ∑ s ∈ W, g s * ((N.prod r s : ℝ) - N.src r s)

omit [Fintype S] [Fintype ρ] in
theorem wΔ_eq (N : ReactionNetwork S ρ) (W : Finset S) (g : S → ℝ) (r : ρ) :
    wΔ N W g r = cdeg W g (N.prod r) - cdeg W g (N.src r) := by
  simp only [wΔ, cdeg, mul_sub, Finset.sum_sub_distrib]

omit [Fintype S] [Fintype ρ] in
/-- **Real-weight path lemma.** Along a directed reaction path from a complex of `g`-weighted
`W`-degree below `D` to one of weighted degree at least `D`, some reaction has source of weighted
degree below `D` and changes the weighted degree. -/
theorem exists_reaction_of_reflTransGen_real (N : ReactionNetwork S ρ) (W : Finset S)
    (g : S → ℝ) {D : ℝ} {a b : S → ℕ} (h : Relation.ReflTransGen N.Reacts a b)
    (ha : cdeg W g a < D) (hb : D ≤ cdeg W g b) :
    ∃ r, cdeg W g (N.src r) < D ∧ wΔ N W g r ≠ 0 := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact absurd (ha.trans_le hb) (lt_irrefl _)
  | @head a c hac _ ih =>
      by_cases hc : cdeg W g c < D
      · exact ih hc
      · obtain ⟨r, rfl, rfl⟩ := hac
        refine ⟨r, ha, ?_⟩
        rw [wΔ_eq]
        linarith [not_lt.1 hc]

omit [Fintype S] [Fintype ρ] in
/-- **Minimal changers increase (real weights).** In a weakly reversible network, a reaction that
changes the `g`-weighted `W`-degree and has the smallest source weighted degree among all such
reactions increases it: otherwise the directed path from its product back to its source would
contain a degree-changing reaction of smaller source degree. -/
theorem wΔ_pos_of_min (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible) (W : Finset S)
    (g : S → ℝ) {r : ρ} (hr : wΔ N W g r ≠ 0)
    (hmin : ∀ r', wΔ N W g r' ≠ 0 → cdeg W g (N.src r) ≤ cdeg W g (N.src r')) :
    0 < wΔ N W g r := by
  by_contra hle
  have hlt : cdeg W g (N.prod r) < cdeg W g (N.src r) := by
    have := lt_of_le_of_ne (not_lt.1 hle) hr
    rw [wΔ_eq] at this
    linarith
  obtain ⟨r', hr'D, hr'ne⟩ :=
    exists_reaction_of_reflTransGen_real N W g (hwr r) hlt le_rfl
  exact absurd (hmin r' hr'ne) (not_le.2 hr'D)

omit [Fintype ρ] in
/-- **Monomial bounds, real exponents.** If each `s ∈ W` lies between `lam ^ e s * dlo s` and
`lam ^ e s * dhi s` and the other species lie in `[m, M]`, the mass-action monomial of `r` lies
between `lo r * lam ^ cdeg W e (src r)` and `hi r * lam ^ cdeg W e (src r)`. -/
theorem monomial_bounds_rpow [DecidableEq S] (N : ReactionNetwork S ρ) {k : ρ → ℝ}
    (hk : ∀ r, 0 < k r) (W : Finset S) {dlo dhi : S → ℝ} (hdlo : ∀ s ∈ W, 0 < dlo s)
    {m M : ℝ} (hm : 0 < m)
    {e x : S → ℝ} {lam : ℝ} (hlam : 0 < lam)
    (hxW : ∀ s ∈ W, lam ^ e s * dlo s ≤ x s ∧ x s ≤ lam ^ e s * dhi s)
    (hxWc : ∀ s ∉ W, m ≤ x s ∧ x s ≤ M) (r : ρ) :
    k r * (∏ s ∈ W, dlo s ^ N.src r s) * (∏ s ∈ Wᶜ, m ^ N.src r s) *
        lam ^ cdeg W e (N.src r) ≤ k r * ∏ s, x s ^ N.src r s ∧
      k r * ∏ s, x s ^ N.src r s ≤ k r * (∏ s ∈ W, dhi s ^ N.src r s) *
        (∏ s ∈ Wᶜ, M ^ N.src r s) * lam ^ cdeg W e (N.src r) := by
  have hsplit : ∏ s, x s ^ N.src r s =
      (∏ s ∈ W, x s ^ N.src r s) * ∏ s ∈ Wᶜ, x s ^ N.src r s :=
    (Finset.prod_mul_prod_compl W _).symm
  have hpw : ∀ d : S → ℝ, ∏ s ∈ W, (lam ^ e s * d s) ^ N.src r s =
      lam ^ cdeg W e (N.src r) * ∏ s ∈ W, d s ^ N.src r s := fun d => by
    rw [cdeg, Real.rpow_sum_of_pos hlam, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun s _ => ?_
    rw [mul_pow, Real.rpow_mul_natCast hlam.le]
  have hl0 : ∀ s ∈ W, 0 ≤ lam ^ e s * dlo s := fun s hs =>
    (mul_pos (Real.rpow_pos_of_pos hlam _) (hdlo s hs)).le
  have hW1 : ∏ s ∈ W, (lam ^ e s * dlo s) ^ N.src r s ≤ ∏ s ∈ W, x s ^ N.src r s :=
    Finset.prod_le_prod₀ (fun s hs => pow_nonneg (hl0 s hs) _)
      fun s hs => pow_le_pow_left₀ (hl0 s hs) (hxW s hs).1 _
  have hW2 : ∏ s ∈ W, x s ^ N.src r s ≤ ∏ s ∈ W, (lam ^ e s * dhi s) ^ N.src r s :=
    Finset.prod_le_prod₀
      (fun s hs => pow_nonneg ((hl0 s hs).trans (hxW s hs).1) _)
      fun s hs => pow_le_pow_left₀ ((hl0 s hs).trans (hxW s hs).1) (hxW s hs).2 _
  have hC1 : ∏ s ∈ Wᶜ, m ^ N.src r s ≤ ∏ s ∈ Wᶜ, x s ^ N.src r s :=
    Finset.prod_le_prod₀ (fun s _ => pow_nonneg hm.le _)
      fun s hs => pow_le_pow_left₀ hm.le (hxWc s (Finset.mem_compl.1 hs)).1 _
  have hC2 : ∏ s ∈ Wᶜ, x s ^ N.src r s ≤ ∏ s ∈ Wᶜ, M ^ N.src r s :=
    Finset.prod_le_prod₀
      (fun s hs => pow_nonneg (hm.le.trans (hxWc s (Finset.mem_compl.1 hs)).1) _)
      fun s hs => pow_le_pow_left₀ (hm.le.trans (hxWc s (Finset.mem_compl.1 hs)).1)
        (hxWc s (Finset.mem_compl.1 hs)).2 _
  rw [hpw] at hW1 hW2
  have hWn : 0 ≤ lam ^ cdeg W e (N.src r) * ∏ s ∈ W, dlo s ^ N.src r s :=
    mul_nonneg (Real.rpow_nonneg hlam.le _)
      (Finset.prod_nonneg fun s hs => pow_nonneg (hdlo s hs).le _)
  have hCn : 0 ≤ ∏ s ∈ Wᶜ, m ^ N.src r s := Finset.prod_nonneg fun s _ => pow_nonneg hm.le _
  have hXn : 0 ≤ ∏ s ∈ W, x s ^ N.src r s := hWn.trans hW1
  have hYn : 0 ≤ ∏ s ∈ Wᶜ, x s ^ N.src r s := hCn.trans hC1
  have hk0 := (hk r).le
  rw [hsplit]
  constructor
  · have := mul_le_mul hW1 hC1 hCn hXn
    have := mul_le_mul_of_nonneg_left this hk0
    linarith [show k r * (∏ s ∈ W, dlo s ^ N.src r s) * (∏ s ∈ Wᶜ, m ^ N.src r s) *
      lam ^ cdeg W e (N.src r) = k r * ((lam ^ cdeg W e (N.src r) *
      ∏ s ∈ W, dlo s ^ N.src r s) * ∏ s ∈ Wᶜ, m ^ N.src r s) by ring]
  · have := mul_le_mul hW2 hC2 hYn (hXn.trans hW2)
    have := mul_le_mul_of_nonneg_left this hk0
    linarith [show k r * (∏ s ∈ W, dhi s ^ N.src r s) * (∏ s ∈ Wᶜ, M ^ N.src r s) *
      lam ^ cdeg W e (N.src r) = k r * ((lam ^ cdeg W e (N.src r) *
      ∏ s ∈ W, dhi s ^ N.src r s) * ∏ s ∈ Wᶜ, M ^ N.src r s) by ring]

/-- **Dominance lemma, real exponents.** Let the species of `W` scale like `lam ^ e_s` (between
`lam ^ e s * dlo s` and `lam ^ e s * dhi s`, `dlo > 0`) for some real exponents `e`, and the other
species lie in `[m, M]`, `m > 0`. Suppose some reaction `r₀` increases the `g`-weighted
`W`-degree and every reaction that decreases it has `e`-degree at least `γ` above that of `r₀`.
Then `∑_{s ∈ W} g_s ẋ_s ≥ 0` once `lam < δ`, where `δ` depends only on `γ` and the data, not on
`e`, `x` or `r₀`: the uniformity the sector-wise gluing needs. No weak reversibility is used
here; it enters through `wΔ_pos_of_min`, which supplies `r₀`. -/
theorem sum_weighted_massActionField_nonneg_of_dominant (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (W : Finset S) (g : S → ℝ)
    {dlo dhi : S → ℝ} (hdlo : ∀ s ∈ W, 0 < dlo s) (hdhi : ∀ s ∈ W, 0 ≤ dhi s)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ > 0, ∀ (e x : S → ℝ) (lam : ℝ), 0 < lam → lam < δ →
      (∀ s ∈ W, lam ^ e s * dlo s ≤ x s ∧ x s ≤ lam ^ e s * dhi s) →
      (∀ s ∉ W, m ≤ x s ∧ x s ≤ M) →
      (∃ r₀, 0 < wΔ N W g r₀ ∧
        ∀ r, wΔ N W g r < 0 → cdeg W e (N.src r₀) + γ ≤ cdeg W e (N.src r)) →
        0 ≤ ∑ s ∈ W, g s * N.massActionField k x s := by
  classical
  let lo : ρ → ℝ := fun r =>
    k r * (∏ s ∈ W, dlo s ^ N.src r s) * ∏ s ∈ Wᶜ, m ^ N.src r s
  let hi : ρ → ℝ := fun r =>
    k r * (∏ s ∈ W, dhi s ^ N.src r s) * ∏ s ∈ Wᶜ, M ^ N.src r s
  have hlo : ∀ r, 0 < lo r := fun r =>
    mul_pos (mul_pos (hk r) (Finset.prod_pos fun s hs => pow_pos (hdlo s hs) _))
      (Finset.prod_pos fun s _ => pow_pos hm _)
  have hhi : ∀ r, 0 ≤ hi r := fun r =>
    mul_nonneg (mul_nonneg (hk r).le (Finset.prod_nonneg fun s hs => pow_nonneg (hdhi s hs) _))
      (Finset.prod_nonneg fun s _ => pow_nonneg (hm.trans_le hmM).le _)
  let A : (S → ℝ) → ρ → ℝ := fun x r => k r * ∏ s, x s ^ N.src r s
  have hsumeq : ∀ x : S → ℝ,
      ∑ s ∈ W, g s * N.massActionField k x s = ∑ r, A x r * wΔ N W g r := by
    intro x
    unfold massActionField
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [A, wΔ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    ring
  -- the uniform constant: smallest `lo r * wΔ r` over increasing reactions
  let P : Finset ρ := univ.filter fun r => 0 < wΔ N W g r
  let c : ℝ := if h : P.Nonempty then P.inf' h (fun r => lo r * wΔ N W g r) else 1
  have hc : 0 < c := by
    simp only [c]
    split_ifs with h
    · rw [Finset.lt_inf'_iff]
      exact fun r hr => mul_pos (hlo r) (Finset.mem_filter.1 hr).2
    · exact one_pos
  have hcle : ∀ r, 0 < wΔ N W g r → c ≤ lo r * wΔ N W g r := by
    intro r hr
    have hP : r ∈ P := Finset.mem_filter.2 ⟨Finset.mem_univ r, hr⟩
    simp only [c]
    split_ifs with h
    · exact Finset.inf'_le (fun r => lo r * wΔ N W g r) hP
    · exact absurd ⟨r, hP⟩ h
  let H : ℝ := ∑ r, hi r * |wΔ N W g r|
  have hH : 0 ≤ H := Finset.sum_nonneg fun r _ => mul_nonneg (hhi r) (abs_nonneg _)
  set δ : ℝ := min 1 ((c / (H + 1)) ^ γ⁻¹) with hδdef
  have hδ : 0 < δ := lt_min one_pos (Real.rpow_pos_of_pos (div_pos hc (by linarith)) _)
  refine ⟨δ, hδ, fun e x lam hlam hlamδ hxW hxWc ⟨r₀, hr₀, hdom⟩ => ?_⟩
  have hlam1 : lam ≤ 1 := (hlamδ.trans_le (min_le_left _ _)).le
  have hlamγ : lam ^ γ * H ≤ c := by
    have h1 : lam < (c / (H + 1)) ^ γ⁻¹ := hlamδ.trans_le (min_le_right _ _)
    have h2 : lam ^ γ < c / (H + 1) := by
      have := Real.rpow_lt_rpow hlam.le h1 hγ
      rwa [← Real.rpow_mul (div_pos hc (by linarith)).le, inv_mul_cancel₀ hγ.ne',
        Real.rpow_one] at this
    rw [lt_div_iff₀ (by linarith)] at h2
    nlinarith [Real.rpow_nonneg hlam.le γ]
  have hb := monomial_bounds_rpow N hk W hdlo hm hlam hxW hxWc
  set D := cdeg W e (N.src r₀)
  have hpD : 0 ≤ lam ^ D := Real.rpow_nonneg hlam.le _
  rw [hsumeq x, ← Finset.add_sum_erase _ _ (Finset.mem_univ r₀)]
  have hr₀b : c * lam ^ D ≤ A x r₀ * wΔ N W g r₀ := by
    have h1 := (hb r₀).1
    have h2 := hcle r₀ hr₀
    have : lo r₀ * lam ^ D * wΔ N W g r₀ ≤ A x r₀ * wΔ N W g r₀ :=
      mul_le_mul_of_nonneg_right h1 hr₀.le
    nlinarith
  have hother : ∀ r, -(hi r * |wΔ N W g r|) * (lam ^ D * lam ^ γ) ≤ A x r * wΔ N W g r := by
    intro r
    have hAn : 0 ≤ A x r :=
      (mul_nonneg (hlo r).le (Real.rpow_nonneg hlam.le _)).trans (hb r).1
    have hq : 0 ≤ hi r * |wΔ N W g r| * (lam ^ D * lam ^ γ) :=
      mul_nonneg (mul_nonneg (hhi r) (abs_nonneg _))
        (mul_nonneg hpD (Real.rpow_nonneg hlam.le _))
    rcases le_or_gt 0 (wΔ N W g r) with hpos | hneg
    · nlinarith [mul_nonneg hAn hpos]
    · have hpow : lam ^ cdeg W e (N.src r) ≤ lam ^ D * lam ^ γ := by
        rw [← Real.rpow_add hlam]
        exact Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (hdom r hneg)
      have h2 : A x r ≤ hi r * (lam ^ D * lam ^ γ) :=
        (hb r).2.trans (mul_le_mul_of_nonneg_left hpow (hhi r))
      have h3 : A x r * |wΔ N W g r| ≤ hi r * (lam ^ D * lam ^ γ) * |wΔ N W g r| :=
        mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      have h4 : -(A x r * |wΔ N W g r|) ≤ A x r * wΔ N W g r := by
        have := neg_abs_le (wΔ N W g r)
        nlinarith
      nlinarith
  have hrest : -(H * (lam ^ D * lam ^ γ)) ≤ ∑ r ∈ univ.erase r₀, A x r * wΔ N W g r := by
    have h1 : ∑ r ∈ univ.erase r₀, -(hi r * |wΔ N W g r|) * (lam ^ D * lam ^ γ) ≤
        ∑ r ∈ univ.erase r₀, A x r * wΔ N W g r :=
      Finset.sum_le_sum fun r _ => hother r
    have h2 : ∑ r ∈ univ.erase r₀, hi r * |wΔ N W g r| ≤ H :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        fun r _ _ => mul_nonneg (hhi r) (abs_nonneg _)
    have h3 : ∑ r ∈ univ.erase r₀, -(hi r * |wΔ N W g r|) * (lam ^ D * lam ^ γ) =
        -((∑ r ∈ univ.erase r₀, hi r * |wΔ N W g r|) * (lam ^ D * lam ^ γ)) := by
      rw [Finset.sum_mul, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun r _ => by ring
    have h4 : (∑ r ∈ univ.erase r₀, hi r * |wΔ N W g r|) * (lam ^ D * lam ^ γ) ≤
        H * (lam ^ D * lam ^ γ) :=
      mul_le_mul_of_nonneg_right h2 (mul_nonneg hpD (Real.rpow_nonneg hlam.le _))
    linarith
  have hfin : H * (lam ^ D * lam ^ γ) ≤ c * lam ^ D := by
    have := mul_le_mul_of_nonneg_left hlamγ hpD
    nlinarith
  linarith

/-- **Minimum of Lyapunov functions (gluing lemma).** Let `L` be continuous on `[a, b]` and,
on `[a, b]`, the pointwise minimum of finitely many functions `F i`, each with a right derivative
`F' i t` at every `t ∈ [a, b)`. If every `F i` has nonnegative right derivative at each time it
attains the minimum, then `L a ≤ L b`. No smoothing across the switching set is needed: this is
how sector-wise weighted masses `F_k(ℓ_{Θ_k})` are glued near a boundary-cone edge. -/
theorem le_of_min_family {ι : Type*} [Finite ι] {L : ℝ → ℝ} {F F' : ι → ℝ → ℝ} {a b : ℝ}
    (hab : a ≤ b) (hL : ContinuousOn L (Icc a b))
    (hLr : ∀ t ∈ Ico a b, ContinuousWithinAt L (Ici t) t)
    (hle : ∀ i, ∀ t ∈ Icc a b, L t ≤ F i t) (hex : ∀ t ∈ Icc a b, ∃ i, F i t = L t)
    (hF : ∀ i, ∀ t ∈ Ico a b, HasDerivWithinAt (F i) (F' i t) (Ici t) t)
    (hpos : ∀ i, ∀ t ∈ Ico a b, F i t = L t → 0 ≤ F' i t) : L a ≤ L b := by
  have key := image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => -L t)
    (B := fun _ => -L a) (B' := fun _ => 0) (a := a) (b := b) hL.neg le_rfl continuousOn_const
    (fun _ _ => hasDerivWithinAt_const _ _ _) ?_ (right_mem_Icc.2 hab)
  · simpa using key
  intro t ht r hr
  refine Filter.Eventually.frequently ?_
  -- inactive functions stay above `L` just to the right of `t`
  have hin : ∀ᶠ z in 𝓝[>] t, ∀ i, F i t ≠ L t → L z < F i z := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : F i t = L t
    · exact Filter.Eventually.of_forall fun _ h => absurd hi h
    · have hlt : L t < F i t := lt_of_le_of_ne (hle i t (Ico_subset_Icc_self ht)) (Ne.symm hi)
      have hc : ContinuousWithinAt (fun z => F i z - L z) (Ioi t) t :=
        ((hF i t ht).continuousWithinAt.sub (hLr t ht)).mono Ioi_subset_Ici_self
      have := hc.eventually (lt_mem_nhds (sub_pos.2 hlt))
      exact this.mono fun z hz _ => sub_pos.1 hz
  -- active functions have right slopes above `-r`
  have hsl : ∀ᶠ z in 𝓝[>] t, ∀ i, F i t = L t → -r < slope (F i) t z := by
    rw [Filter.eventually_all]
    intro i
    by_cases hi : F i t = L t
    · have ht' := (hasDerivWithinAt_iff_tendsto_slope' (lt_irrefl t)).1
        ((hF i t ht).mono Ioi_subset_Ici_self)
      exact (ht'.eventually (lt_mem_nhds (by linarith [hpos i t ht hi]))).mono
        fun _ hz _ => hz
    · exact Filter.Eventually.of_forall fun _ h => absurd h hi
  have hmem : ∀ᶠ z in 𝓝[>] t, z ∈ Ioo t b := Ioo_mem_nhdsGT ht.2
  filter_upwards [hin, hsl, hmem] with z hz1 hz2 hz3
  have hzI : z ∈ Icc a b := ⟨ht.1.trans hz3.1.le, hz3.2.le⟩
  obtain ⟨j, hj⟩ := hex z hzI
  have hjact : F j t = L t := by
    by_contra hne
    exact absurd hj (hz1 j hne).ne'
  have h1 := hz2 j hjact
  have hzt : 0 < z - t := sub_pos.2 hz3.1
  simp only [slope_def_field] at h1 ⊢
  rw [lt_div_iff₀ hzt] at h1
  rw [div_lt_iff₀ hzt]
  linarith

/-! ### Section 9: Assembly pieces for boundary-cone edges

Two assembly steps for the cone-coordinate gluing. Cone coordinates
(`exists_cone_generators_of_finrank`): when the restriction of the stoichiometric subspace to `W`
is at most two-dimensional and meets the open orthant, every vector of `V` that is nonnegative on
`W` is `u • d₁ + v • d₂` on `W`, with `u, v ≥ 0`, `u + v` its `W`-mass, and fixed `d₁, d₂ ≥ 0` of
`W`-mass one. Per-direction validity (`exists_weighted_nonneg_near`): for a weakly reversible
network and any weight vector `g`, the weighted mass `∑_{s ∈ W} g_s x_s` is nondecreasing
wherever the `W`-species scale like `lam ^ e_s` with exponents `e` close to `g` (measured on the
source complexes), uniformly for small `lam`. -/

/-- The `g`-weighted derivative of the `W`-species is the sum over reactions of the
monomial times the weighted degree change. -/
theorem sum_weighted_massActionField_eq (N : ReactionNetwork S ρ) (k : ρ → ℝ) (W : Finset S)
    (g x : S → ℝ) :
    ∑ s ∈ W, g s * N.massActionField k x s =
      ∑ r, (k r * ∏ s, x s ^ N.src r s) * wΔ N W g r := by
  unfold massActionField
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [wΔ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  ring

omit [Fintype S] [Fintype ρ] in
/-- **Degree gap (weak reversibility).** If some reaction changes the `g`-weighted `W`-degree,
then some reaction increases it, and every reaction that decreases it has source degree at least
`γ > 0` above that of the increasing one. -/
theorem exists_gap_of_wr [Finite ρ] (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible)
    (W : Finset S) (g : S → ℝ) (hch : ∃ r, wΔ N W g r ≠ 0) :
    ∃ γ > 0, ∃ r₀, 0 < wΔ N W g r₀ ∧
      ∀ r, wΔ N W g r < 0 → cdeg W g (N.src r₀) + γ ≤ cdeg W g (N.src r) := by
  classical
  have := Fintype.ofFinite ρ
  set C : Finset ρ := univ.filter fun r => wΔ N W g r ≠ 0 with hCdef
  have hC : C.Nonempty := by
    obtain ⟨r, hr⟩ := hch
    exact ⟨r, by simp [C, hr]⟩
  obtain ⟨r₀, hr₀C, hmin⟩ := C.exists_min_image (fun r => cdeg W g (N.src r)) hC
  have hr₀ne : wΔ N W g r₀ ≠ 0 := (Finset.mem_filter.1 hr₀C).2
  have hmin' : ∀ r', wΔ N W g r' ≠ 0 → cdeg W g (N.src r₀) ≤ cdeg W g (N.src r') :=
    fun r' hr' => hmin r' (by simp [C, hr'])
  have hpos := wΔ_pos_of_min N hwr W g hr₀ne hmin'
  have hstrict : ∀ r, wΔ N W g r < 0 → cdeg W g (N.src r₀) < cdeg W g (N.src r) := by
    intro r hr
    refine lt_of_le_of_ne (hmin' r hr.ne) fun heq => ?_
    have := wΔ_pos_of_min N hwr W g hr.ne fun r' hr' => by
      rw [← heq]
      exact hmin' r' hr'
    linarith
  set L : Finset ρ := univ.filter fun r => wΔ N W g r < 0 with hLdef
  by_cases hL : L.Nonempty
  · obtain ⟨r₁, hr₁, hr₁min⟩ := L.exists_min_image (fun r => cdeg W g (N.src r)) hL
    refine ⟨cdeg W g (N.src r₁) - cdeg W g (N.src r₀),
      sub_pos.2 (hstrict r₁ (Finset.mem_filter.1 hr₁).2), r₀, hpos, fun r hr => ?_⟩
    have := hr₁min r (by simp [L, hr])
    linarith
  · exact ⟨1, one_pos, r₀, hpos, fun r hr => absurd ⟨r, by simp [L, hr]⟩ hL⟩

/-- **Per-direction validity of a weighted mass.** For a weakly reversible network with positive
rate constants and any weights `g`, there are `η, δ > 0` such that the `g`-weighted
`W`-mass is nondecreasing (`∑_{s ∈ W} g_s ẋ_s ≥ 0`) at every state whose `W`-species lie between
`lam ^ e s * dlo s` and `lam ^ e s * dhi s` (other species in `[m, M]`), for `0 < lam < δ` and
any exponents `e` whose source degrees are within `η` of the `g`-degrees. Degree-neutral
reactions (for instance neutral cycles) contribute exactly zero. This is the per-zone input of
the min-gluing near a boundary-cone edge (`g = e_Θ`, `e = e_θ`, `θ` near `Θ`). -/
theorem exists_weighted_nonneg_near (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (W : Finset S) (g : S → ℝ)
    {dlo dhi : S → ℝ} (hdlo : ∀ s ∈ W, 0 < dlo s) (hdhi : ∀ s ∈ W, 0 ≤ dhi s)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ η > 0, ∃ δ > 0, ∀ (e x : S → ℝ) (lam : ℝ), 0 < lam → lam < δ →
      (∀ r, |cdeg W e (N.src r) - cdeg W g (N.src r)| ≤ η) →
      (∀ s ∈ W, lam ^ e s * dlo s ≤ x s ∧ x s ≤ lam ^ e s * dhi s) →
      (∀ s ∉ W, m ≤ x s ∧ x s ≤ M) →
        0 ≤ ∑ s ∈ W, g s * N.massActionField k x s := by
  by_cases hch : ∃ r, wΔ N W g r ≠ 0
  · obtain ⟨γ, hγ, r₀, hr₀, hgap⟩ := exists_gap_of_wr N hwr W g hch
    obtain ⟨δ, hδ, hdom⟩ := sum_weighted_massActionField_nonneg_of_dominant N hk W g hdlo hdhi
      hm hmM (show 0 < γ / 3 by positivity)
    refine ⟨γ / 3, by positivity, δ, hδ, fun e x lam hlam hlamδ hne hxW hxWc =>
      hdom e x lam hlam hlamδ hxW hxWc ⟨r₀, hr₀, fun r hr => ?_⟩⟩
    have h1 := abs_le.1 (hne r₀)
    have h2 := abs_le.1 (hne r)
    have h3 := hgap r hr
    linarith [h1.2, h2.1]
  · push Not at hch
    refine ⟨1, one_pos, 1, one_pos, fun e x lam _ _ _ _ _ => ?_⟩
    rw [sum_weighted_massActionField_eq]
    simp [hch]

omit [Fintype S] in
/-- If the restriction of `V` to `W` has dimension at most two and `V` contains a vector positive
on `W`, then the vectors of `V` with zero `W`-mass all have proportional restrictions to `W`. -/
theorem exists_mul_of_sum_eq_zero [Finite S] (V : Submodule ℝ (S → ℝ)) (W : Finset S)
    (hdim : Module.finrank ℝ (V.map (restrictTo W)) ≤ 2) {q : S → ℝ} (hqV : q ∈ V)
    (hq : ∀ s ∈ W, 0 < q s) (hW : W.Nonempty) :
    ∃ r : S → ℝ, ∀ w ∈ V, ∑ s ∈ W, w s = 0 → ∃ μ : ℝ, ∀ s ∈ W, w s = μ * r s := by
  classical
  set V' := V.map (restrictTo W)
  let σ : (W → ℝ) →ₗ[ℝ] ℝ := ∑ i : W, LinearMap.proj i
  have hσ : ∀ f : W → ℝ, σ f = ∑ i : W, f i := fun f => by simp [σ]
  have hσW : ∀ w : S → ℝ, σ (restrictTo W w) = ∑ s ∈ W, w s := fun w => by
    rw [hσ]
    simp only [restrictTo, LinearMap.funLeft_apply]
    exact Finset.sum_coe_sort W (fun s => w s)
  set Z := V' ⊓ LinearMap.ker σ
  have hlt : Z < V' := by
    refine lt_of_le_of_ne inf_le_left fun heq => ?_
    have hmem : restrictTo W q ∈ Z := heq ▸ Submodule.mem_map_of_mem hqV
    have h0 := (Submodule.mem_inf.1 hmem).2
    rw [LinearMap.mem_ker, hσW] at h0
    exact (Finset.sum_pos hq hW).ne' h0
  have hZ : Module.finrank ℝ Z ≤ 1 := by
    have := Submodule.finrank_lt_finrank_of_lt hlt
    omega
  obtain ⟨b, hb⟩ := finrank_le_one_iff.1 hZ
  refine ⟨fun s => if h : s ∈ W then (b : W → ℝ) ⟨s, h⟩ else 0, fun w hw hw0 => ?_⟩
  have hwZ : restrictTo W w ∈ Z :=
    Submodule.mem_inf.2 ⟨Submodule.mem_map_of_mem hw, by rw [LinearMap.mem_ker, hσW, hw0]⟩
  obtain ⟨c, hc⟩ := hb ⟨restrictTo W w, hwZ⟩
  refine ⟨c, fun s hs => ?_⟩
  have h := congrArg (fun z : Z => (z : W → ℝ) ⟨s, hs⟩) hc
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul] at h
  simp only [hs, dite_true]
  rw [h]
  simp [restrictTo, LinearMap.funLeft]

omit [Fintype S] in
/-- **Cone coordinates.** Let `V` contain a vector `q` positive on `W`, and let the vectors of `V`
with zero `W`-mass have proportional restrictions to `W`. Then there are `d₁, d₂`, nonnegative
on `W` and of `W`-mass one, such that every vector of `V` that is nonnegative on `W` equals
`u • d₁ + v • d₂` on `W` for some `u, v ≥ 0` with `u + v` its `W`-mass. (The transverse cone
`π_W(V) ∩ ℝ≥0^W` is spanned by the two ends of the segment of its points of mass one.) -/
theorem exists_cone_generators (V : Submodule ℝ (S → ℝ)) (W : Finset S) (hW : W.Nonempty)
    {q : S → ℝ} (hqV : q ∈ V) (hq : ∀ s ∈ W, 0 < q s)
    (hprop : ∃ r : S → ℝ, ∀ w ∈ V, ∑ s ∈ W, w s = 0 → ∃ μ : ℝ, ∀ s ∈ W, w s = μ * r s) :
    ∃ d₁ d₂ : S → ℝ, (∀ s ∈ W, 0 ≤ d₁ s) ∧ (∀ s ∈ W, 0 ≤ d₂ s) ∧
      ∑ s ∈ W, d₁ s = 1 ∧ ∑ s ∈ W, d₂ s = 1 ∧
      (∀ w ∈ V, (∀ s ∈ W, 0 ≤ w s) → ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
        u + v = ∑ s ∈ W, w s ∧ ∀ s ∈ W, w s = u * d₁ s + v * d₂ s) ∧
      ((¬ ∃ c > 0, ∀ w ∈ V, (∀ s ∈ W, 0 ≤ w s) → ∀ s ∈ W, c * ∑ s' ∈ W, w s' ≤ w s) →
        (∃ s ∈ W, d₁ s = 0) ∧ ∃ s ∈ W, d₂ s = 0) := by
  classical
  obtain ⟨r, hr⟩ := hprop
  have hσq : 0 < ∑ s ∈ W, q s := Finset.sum_pos hq hW
  set qh : S → ℝ := (∑ s ∈ W, q s)⁻¹ • q with hqhdef
  have hqhV : qh ∈ V := V.smul_mem _ hqV
  have hqh : ∀ s ∈ W, 0 < qh s := fun s hs => by
    simp only [qh, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 hσq) (hq s hs)
  have hσqh : ∑ s ∈ W, qh s = 1 := by
    simp only [qh, Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact inv_mul_cancel₀ hσq.ne'
  -- every `w ∈ V` is `σ • qh + μ • r` on `W`, `σ` its mass
  have hdec : ∀ w ∈ V, ∃ μ : ℝ, ∀ s ∈ W, w s = (∑ s' ∈ W, w s') * qh s + μ * r s := by
    intro w hw
    obtain ⟨μ, hμ⟩ := hr (w - (∑ s' ∈ W, w s') • qh) (V.sub_mem hw (V.smul_mem _ hqhV))
      (by simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_sub_distrib,
            ← Finset.mul_sum, hσqh, mul_one, sub_self])
    refine ⟨μ, fun s hs => ?_⟩
    have := hμ s hs
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  -- the zero-mass part along `r` vanishes on the cone unless `r` has mass zero and is nonzero
  by_cases hgood : ∑ s ∈ W, r s = 0 ∧ ∃ s ∈ W, r s ≠ 0
  swap
  · -- the cone is the ray of `qh`
    have hray : ∀ w ∈ V, (∀ s ∈ W, 0 ≤ w s) → ∀ s ∈ W, w s = (∑ s' ∈ W, w s') * qh s := by
      intro w hw hw0
      obtain ⟨μ, hμ⟩ := hdec w hw
      have hμr : ∀ s ∈ W, μ * r s = 0 := by
        have hsum := Finset.sum_congr rfl hμ
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hσqh, mul_one] at hsum
        have hμ0 : μ * ∑ s ∈ W, r s = 0 := by linarith
        rcases mul_eq_zero.1 hμ0 with h | h
        · intro s _; rw [h, zero_mul]
        · intro s hs
          by_contra hne
          exact hgood ⟨h, s, hs, fun h' => hne (by rw [h', mul_zero])⟩
      intro s hs
      rw [hμ s hs, hμr s hs, add_zero]
    refine ⟨qh, qh, fun s hs => (hqh s hs).le, fun s hs => (hqh s hs).le, hσqh, hσqh,
      fun w hw hw0 => ?_, fun hnc => ?_⟩
    swap
    · exfalso
      obtain ⟨s₀, hs₀, hmin⟩ := W.exists_min_image qh hW
      refine hnc ⟨qh s₀, hqh s₀ hs₀, fun w hw hw0 s hs => ?_⟩
      rw [hray w hw hw0 s hs, mul_comm]
      exact mul_le_mul_of_nonneg_left (hmin s hs) (Finset.sum_nonneg hw0)
    obtain ⟨μ, hμ⟩ := hdec w hw
    have hμr : ∀ s ∈ W, μ * r s = 0 := by
      have hsum := Finset.sum_congr rfl hμ
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hσqh, mul_one] at hsum
      have hμ0 : μ * ∑ s ∈ W, r s = 0 := by linarith
      rcases mul_eq_zero.1 hμ0 with h | h
      · intro s _; rw [h, zero_mul]
      · intro s hs
        by_contra hne
        exact hgood ⟨h, s, hs, fun h' => hne (by rw [h', mul_zero])⟩
    refine ⟨∑ s ∈ W, w s, 0, Finset.sum_nonneg hw0, le_rfl, add_zero _, fun s hs => ?_⟩
    rw [hμ s hs, hμr s hs]
    ring
  obtain ⟨hrs, s₀, hs₀, hrs₀⟩ := hgood
  -- `r` takes both signs on `W`
  have hpos : ∃ s ∈ W, 0 < r s := by
    by_contra h
    push Not at h
    exact hrs₀ ((Finset.sum_eq_zero_iff_of_nonpos h).1 hrs s₀ hs₀)
  have hneg : ∃ s ∈ W, r s < 0 := by
    by_contra h
    push Not at h
    exact hrs₀ ((Finset.sum_eq_zero_iff_of_nonneg h).1 hrs s₀ hs₀)
  obtain ⟨sp, hsp, hrsp⟩ := hpos
  obtain ⟨sn, hsn, hrsn⟩ := hneg
  set T : Set ℝ := {t | ∀ s ∈ W, 0 ≤ qh s + t * r s} with hTdef
  have h0T : (0 : ℝ) ∈ T := fun s hs => by simpa using (hqh s hs).le
  have hTc : IsClosed T := by
    have : T = ⋂ s ∈ W, {t : ℝ | 0 ≤ qh s + t * r s} := by ext t; simp [T]
    rw [this]
    exact isClosed_biInter fun s _ =>
      isClosed_le continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hTa : BddAbove T := ⟨qh sn / -r sn, fun t ht => by
    have := ht sn hsn
    rw [le_div_iff₀ (by linarith)]
    nlinarith⟩
  have hTb : BddBelow T := ⟨-(qh sp / r sp), fun t ht => by
    have := ht sp hsp
    rw [neg_le, neg_le_iff_add_nonneg', ← sub_nonneg]
    have : t + qh sp / r sp = (qh sp + t * r sp) / r sp := by field_simp; ring
    rw [sub_zero, this]
    exact div_nonneg (by linarith) hrsp.le⟩
  have ht₁ : sInf T ∈ T := hTc.csInf_mem ⟨0, h0T⟩ hTb
  have ht₂ : sSup T ∈ T := hTc.csSup_mem ⟨0, h0T⟩ hTa
  set t₁ := sInf T
  set t₂ := sSup T
  have hsumd : ∀ t : ℝ, ∑ s ∈ W, (qh s + t * r s) = 1 := fun t => by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hσqh, hrs, mul_zero, add_zero]
  -- each end of the segment has a zero on `W`
  have hopen : IsOpen {t : ℝ | ∀ s ∈ W, 0 < qh s + t * r s} := by
    have : {t : ℝ | ∀ s ∈ W, 0 < qh s + t * r s} = ⋂ s ∈ W, {t : ℝ | 0 < qh s + t * r s} := by
      ext t; simp
    rw [this]
    exact isOpen_biInter_finset fun s _ =>
      isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hzero : ∀ t ∈ T, (t ≤ sInf T ∨ sSup T ≤ t) → ∃ s ∈ W, qh s + t * r s = 0 := by
    intro t htT hend
    by_contra h
    push Not at h
    have hp : ∀ s ∈ W, 0 < qh s + t * r s := fun s hs => lt_of_le_of_ne (htT s hs) (h s hs).symm
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hopen t hp
    have hin : ∀ t' : ℝ, |t' - t| < ε → t' ∈ T := fun t' ht' s hs =>
      (hball (by rw [Metric.mem_ball, Real.dist_eq]; exact ht') s hs).le
    rcases hend with hend | hend
    · have := csInf_le hTb (hin (t - ε / 2) (by rw [abs_lt]; constructor <;> linarith))
      linarith
    · have := le_csSup hTa (hin (t + ε / 2) (by rw [abs_lt]; constructor <;> linarith))
      linarith
  refine ⟨fun s => qh s + t₁ * r s, fun s => qh s + t₂ * r s, ht₁, ht₂, hsumd t₁, hsumd t₂,
    fun w hw hw0 => ?_, fun _ => ⟨hzero t₁ ht₁ (Or.inl le_rfl), hzero t₂ ht₂ (Or.inr le_rfl)⟩⟩
  obtain ⟨μ, hμ⟩ := hdec w hw
  set σ := ∑ s ∈ W, w s with hσdef
  rcases (Finset.sum_nonneg hw0).eq_or_lt with hσ0 | hσ0
  · -- zero mass: `w = 0` on `W`
    have hw00 := (Finset.sum_eq_zero_iff_of_nonneg hw0).1 hσ0.symm
    exact ⟨0, 0, le_rfl, le_rfl, by linarith, fun s hs => by rw [hw00 s hs]; ring⟩
  set t := μ / σ
  have hμt : μ = σ * t := by
    simp only [t]
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_self hσ0.ne', mul_one]
  have htT : t ∈ T := fun s hs => by
    have h1 := hw0 s hs
    rw [hμ s hs, hμt] at h1
    have : σ * (qh s + t * r s) = σ * qh s + σ * t * r s := by ring
    nlinarith
  have h1 : t₁ ≤ t := csInf_le hTb htT
  have h2 : t ≤ t₂ := le_csSup hTa htT
  rcases h1.eq_or_lt with h1e | h1l
  · refine ⟨σ, 0, hσ0.le, le_rfl, add_zero _, fun s hs => ?_⟩
    rw [hμ s hs, hμt, ← h1e]
    ring
  have hd : 0 < t₂ - t₁ := by linarith
  refine ⟨σ * (t₂ - t) / (t₂ - t₁), σ * (t - t₁) / (t₂ - t₁),
    div_nonneg (mul_nonneg hσ0.le (by linarith)) hd.le,
    div_nonneg (mul_nonneg hσ0.le (by linarith)) hd.le, ?_, fun s hs => ?_⟩
  · field_simp
    ring
  · rw [hμ s hs, hμt]
    field_simp
    ring

omit [Fintype S] in
/-- **Cone coordinates for an edge.** If the restriction of `V` to `W` has dimension at most two
and `V` contains a vector positive on `W`, the cone of vectors of `V` nonnegative on `W` is
spanned, on `W`, by two vectors `d₁, d₂ ≥ 0` of `W`-mass one, with the coordinates summing to the
`W`-mass. -/
theorem exists_cone_generators_of_finrank [Finite S] (V : Submodule ℝ (S → ℝ)) (W : Finset S)
    (hdim : Module.finrank ℝ (V.map (restrictTo W)) ≤ 2) (hW : W.Nonempty) {q : S → ℝ}
    (hqV : q ∈ V) (hq : ∀ s ∈ W, 0 < q s) :
    ∃ d₁ d₂ : S → ℝ, (∀ s ∈ W, 0 ≤ d₁ s) ∧ (∀ s ∈ W, 0 ≤ d₂ s) ∧
      ∑ s ∈ W, d₁ s = 1 ∧ ∑ s ∈ W, d₂ s = 1 ∧
      (∀ w ∈ V, (∀ s ∈ W, 0 ≤ w s) → ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧
        u + v = ∑ s ∈ W, w s ∧ ∀ s ∈ W, w s = u * d₁ s + v * d₂ s) ∧
      ((¬ ∃ c > 0, ∀ w ∈ V, (∀ s ∈ W, 0 ≤ w s) → ∀ s ∈ W, c * ∑ s' ∈ W, w s' ≤ w s) →
        (∃ s ∈ W, d₁ s = 0) ∧ ∃ s ∈ W, d₂ s = 0) :=
  exists_cone_generators V W hW hqV hq (exists_mul_of_sum_eq_zero V W hdim hqV hq hW)


/-! ### Section 10: Validity of the weighted masses over all directions (step b')

The transverse species of a boundary-cone edge scale like `λ ^ α` (where `x_W ∝ d₁`), `λ ^ β`
(where `x_W ∝ d₂`) and `λ` (elsewhere on `W`), with `min (α, β) ≈ 1`; the direction of the state
is `σ = β - α`. A source complex `y` then has degree `dirDeg (A y) (B y) (C y) σ`, piecewise affine
in `σ` with a kink at `0`. The order of the source degrees changes only at finitely many
breakpoints; the weighted mass of the breakpoint `b_i` keeps its strict order, with a uniform
margin, on the whole zone between the neighbouring breakpoints (`exists_breakpoint_chain`), and a
margin is all the dominance lemma needs (`exists_weighted_nonneg_of_margin`). The two ends of the
chain are rays (`σ → ±∞`), covered by the first and last breakpoint. -/

/-- Degree of a complex with `W`-degrees `A` (on the `d₁`-only species), `B` (on the `d₂`-only
species) and `C` (on the rest of `W`) in the direction `σ`: the exponents are `1 + max (-σ) 0`,
`1 + max σ 0` and `1`. -/
def dirDeg (A B C σ : ℝ) : ℝ := A * (1 + max (-σ) 0) + B * (1 + max σ 0) + C

theorem dirDeg_of_nonneg {A B C σ : ℝ} (hσ : 0 ≤ σ) : dirDeg A B C σ = A + B + C + σ * B := by
  simp only [dirDeg, max_eq_right (neg_nonpos.2 hσ), max_eq_left hσ]
  ring

theorem dirDeg_of_nonpos {A B C σ : ℝ} (hσ : σ ≤ 0) :
    dirDeg A B C σ = A + B + C + σ * (-A) := by
  simp only [dirDeg, max_eq_left (neg_nonneg.2 hσ), max_eq_right hσ]
  ring

/-- An affine function positive at `y` and without a zero in `(x, y)` keeps a quarter of its value
at `y` on the last three quarters of `[x, y]`. -/
theorem quarter_le_left {K s x y σ : ℝ} (hxy : x < y) (hy : 0 < K + y * s)
    (hz : 0 < s → ¬ (x < -K / s ∧ -K / s < y)) (hσ : (3 * x + y) / 4 ≤ σ) (hσy : σ ≤ y) :
    (K + y * s) / 4 ≤ K + σ * s := by
  have hx : 0 ≤ K + x * s := by
    by_contra hneg
    push Not at hneg
    have hs : 0 < s := by nlinarith
    refine hz hs ⟨?_, ?_⟩
    · rw [lt_div_iff₀ hs]; linarith
    · rw [div_lt_iff₀ hs]; linarith
  rcases le_or_gt 0 s with hs | hs
  · nlinarith
  · nlinarith

/-- Mirror image of `quarter_le_left`: positive at `x`, no zero in `(x, y)`, first three
quarters. -/
theorem quarter_le_right {K s x y σ : ℝ} (hxy : x < y) (hx : 0 < K + x * s)
    (hz : s < 0 → ¬ (x < -K / s ∧ -K / s < y)) (hσx : x ≤ σ) (hσ : σ ≤ (x + 3 * y) / 4) :
    (K + x * s) / 4 ≤ K + σ * s := by
  have hy : 0 ≤ K + y * s := by
    by_contra hneg
    push Not at hneg
    have hs : s < 0 := by nlinarith
    refine hz hs ⟨?_, ?_⟩
    · rw [lt_div_iff_of_neg hs]; linarith
    · rw [div_lt_iff_of_neg hs]; linarith
  rcases le_or_gt s 0 with hs | hs
  · nlinarith
  · nlinarith

/-- An affine function positive at `y` with no zero below `y` does not decrease to the left. -/
theorem le_of_ray_left {K s y σ : ℝ} (hy : 0 < K + y * s) (hz : 0 < s → y ≤ -K / s)
    (hσ : σ ≤ y) : K + y * s ≤ K + σ * s := by
  rcases le_or_gt s 0 with hs | hs
  · nlinarith
  · have := hz hs
    rw [le_div_iff₀ hs] at this
    linarith

/-- An affine function positive at `x` with no zero above `x` does not decrease to the right. -/
theorem le_of_ray_right {K s x σ : ℝ} (hx : 0 < K + x * s) (hz : s < 0 → -K / s ≤ x)
    (hσ : x ≤ σ) : K + x * s ≤ K + σ * s := by
  rcases le_or_gt 0 s with hs | hs
  · nlinarith
  · have := hz hs
    rw [div_le_iff_of_neg hs] at this
    linarith


/-- **Breakpoint chain.** For finitely many complexes with degrees `A, B, C`, there are finitely
many breakpoints `b 0 < b 1 < ⋯ < b n` (`0` among them) and a margin `γ > 0` such that the strict
order of the degrees at `b i` persists, with margin `γ`, at every direction `σ` between the
quarter points towards the neighbouring breakpoints (all `σ ≤ b i` for `i = 0`, all `σ ≥ b i`
for `i = n`). So the weighted mass of `b i` can serve on its whole zone. -/
theorem exists_breakpoint_chain {ι : Type*} [Finite ι] (A B C : ι → ℝ) :
    ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ, StrictMono b ∧ (∃ i, b i = 0) ∧ ∃ γ > 0, ∀ i σ,
      (∀ j : Fin (n + 1), j.val + 1 = i.val → (3 * b j + b i) / 4 ≤ σ) →
      (∀ j : Fin (n + 1), i.val + 1 = j.val → σ ≤ (b i + 3 * b j) / 4) →
      ∀ y y', dirDeg (A y) (B y) (C y) (b i) < dirDeg (A y') (B y') (C y') (b i) →
        dirDeg (A y) (B y) (C y) σ + γ ≤ dirDeg (A y') (B y') (C y') σ := by
  classical
  have := Fintype.ofFinite ι
  let D : ι × ι → ℝ → ℝ := fun p σ =>
    dirDeg (A p.2) (B p.2) (C p.2) σ - dirDeg (A p.1) (B p.1) (C p.1) σ
  let K : ι × ι → ℝ := fun p => (A p.2 + B p.2 + C p.2) - (A p.1 + B p.1 + C p.1)
  let sB : ι × ι → ℝ := fun p => B p.2 - B p.1
  let sA : ι × ι → ℝ := fun p => -(A p.2 - A p.1)
  have hDpos : ∀ p σ, 0 ≤ σ → D p σ = K p + σ * sB p := fun p σ hσ => by
    simp only [D, K, sB, dirDeg_of_nonneg hσ]
    ring
  have hDneg : ∀ p σ, σ ≤ 0 → D p σ = K p + σ * sA p := fun p σ hσ => by
    simp only [D, K, sA, dirDeg_of_nonpos hσ]
    ring
  let P : Finset ℝ :=
    insert 0 (univ.image (fun p => -K p / sB p) ∪ univ.image (fun p => -K p / sA p))
  have h0P : (0 : ℝ) ∈ P := mem_insert_self _ _
  have hmemB : ∀ p, -K p / sB p ∈ P := fun p =>
    mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ (mem_univ p)))
  have hmemA : ∀ p, -K p / sA p ∈ P := fun p =>
    mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ (mem_univ p)))
  have hcard : P.card = (P.card - 1) + 1 :=
    (Nat.succ_pred_eq_of_pos (card_pos.2 ⟨0, h0P⟩)).symm
  set n := P.card - 1
  let b := P.orderEmbOfFin hcard
  have hmono : StrictMono b := b.strictMono
  have hPb : ∀ z ∈ P, ∃ k, b k = z := fun z hz => by
    have : z ∈ Set.range b := by
      rw [Finset.range_orderEmbOfFin]
      exact hz
    exact this
  have hgap : ∀ i j : Fin (n + 1), j.val + 1 = i.val → ∀ z ∈ P, ¬ (b j < z ∧ z < b i) := by
    rintro i j hji z hz ⟨h1, h2⟩
    obtain ⟨k, rfl⟩ := hPb z hz
    have h1' := hmono.lt_iff_lt.1 h1
    have h2' := hmono.lt_iff_lt.1 h2
    rw [Fin.lt_def] at h1' h2'
    omega
  have hfirst : ∀ i : Fin (n + 1), (∀ j : Fin (n + 1), j.val + 1 ≠ i.val) →
      ∀ z ∈ P, b i ≤ z := by
    intro i hi z hz
    obtain ⟨k, rfl⟩ := hPb z hz
    refine hmono.monotone ?_
    rw [Fin.le_iff_val_le_val]
    by_contra h
    push Not at h
    exact hi ⟨i.val - 1, by omega⟩ (by simp only; omega)
  have hlast : ∀ i : Fin (n + 1), (∀ j : Fin (n + 1), i.val + 1 ≠ j.val) →
      ∀ z ∈ P, z ≤ b i := by
    intro i hi z hz
    obtain ⟨k, rfl⟩ := hPb z hz
    refine hmono.monotone ?_
    rw [Fin.le_iff_val_le_val]
    by_contra h
    push Not at h
    exact hi ⟨i.val + 1, by omega⟩ rfl
  have hside : ∀ i j : Fin (n + 1), j.val + 1 = i.val → b i ≤ 0 ∨ 0 ≤ b j := by
    intro i j hji
    by_contra h
    push Not at h
    exact hgap i j hji 0 h0P ⟨h.2, h.1⟩
  have key : ∀ (i : Fin (n + 1)) σ,
      (∀ j : Fin (n + 1), j.val + 1 = i.val → (3 * b j + b i) / 4 ≤ σ) →
      (∀ j : Fin (n + 1), i.val + 1 = j.val → σ ≤ (b i + 3 * b j) / 4) →
      ∀ p, 0 < D p (b i) → D p (b i) / 4 ≤ D p σ := by
    intro i σ hlo hhi p hp
    rcases le_total σ (b i) with hσ | hσ
    · by_cases hpred : ∃ j : Fin (n + 1), j.val + 1 = i.val
      · obtain ⟨j, hj⟩ := hpred
        have hlo' := hlo j hj
        have hji : b j < b i := hmono (by rw [Fin.lt_def]; omega)
        rcases hside i j hj with hneg | hpos
        · rw [hDneg p _ hneg] at hp ⊢
          rw [hDneg p σ (hσ.trans hneg)]
          exact quarter_le_left hji hp (fun _ hz => hgap i j hj _ (hmemA p) hz) hlo' hσ
        · have hσ0 : 0 ≤ σ := by linarith
          rw [hDpos p _ (hpos.trans hji.le)] at hp ⊢
          rw [hDpos p σ hσ0]
          exact quarter_le_left hji hp (fun _ hz => hgap i j hj _ (hmemB p) hz) hlo' hσ
      · push Not at hpred
        have hb0 : b i ≤ 0 := hfirst i hpred 0 h0P
        rw [hDneg p _ hb0] at hp ⊢
        rw [hDneg p σ (hσ.trans hb0)]
        have := le_of_ray_left hp (fun _ => hfirst i hpred _ (hmemA p)) hσ
        linarith
    · by_cases hsucc : ∃ j : Fin (n + 1), i.val + 1 = j.val
      · obtain ⟨j, hj⟩ := hsucc
        have hhi' := hhi j hj
        have hij : b i < b j := hmono (by rw [Fin.lt_def]; omega)
        rcases hside j i hj with hneg | hpos
        · have hσ0 : σ ≤ 0 := by linarith
          rw [hDneg p _ (hij.le.trans hneg)] at hp ⊢
          rw [hDneg p σ hσ0]
          exact quarter_le_right hij hp (fun _ hz => hgap j i hj _ (hmemA p) hz) hσ hhi'
        · rw [hDpos p _ hpos] at hp ⊢
          rw [hDpos p σ (hpos.trans hσ)]
          exact quarter_le_right hij hp (fun _ hz => hgap j i hj _ (hmemB p) hz) hσ hhi'
      · push Not at hsucc
        have hb0 : 0 ≤ b i := hlast i hsucc 0 h0P
        rw [hDpos p _ hb0] at hp ⊢
        rw [hDpos p σ (hb0.trans hσ)]
        have := le_of_ray_right hp (fun _ => hlast i hsucc _ (hmemB p)) hσ
        linarith
  obtain ⟨γ, hγ, hγle⟩ := exists_pos_le_forall
    (fun q : Fin (n + 1) × (ι × ι) => if 0 < D q.2 (b q.1) then D q.2 (b q.1) / 4 else 1)
    (fun q => by
      split_ifs with h
      · positivity
      · exact one_pos)
  refine ⟨n, b, hmono, hPb 0 h0P, γ, hγ, fun i σ hlo hhi y y' hyy' => ?_⟩
  have hp : 0 < D (y, y') (b i) := by simp only [D]; linarith
  have h1 := hγle (i, (y, y'))
  simp only [hp, ite_true] at h1
  have h2 := key i σ hlo hhi (y, y') hp
  simp only [D] at h2
  linarith

/-- **Validity from a margin.** For a weakly reversible network with positive rate constants, any
weights `g` and any margin `γ > 0`, there is `δ > 0` such that the `g`-weighted `W`-mass is
nondecreasing at every state whose `W`-species lie between `lam ^ e s * dlo s` and
`lam ^ e s * dhi s` (others in `[m, M]`, `0 < lam < δ`), for any exponents `e` that keep the
strict order of the `g`-degrees of the source complexes with margin `γ`. Unlike
`exists_weighted_nonneg_near`, `e` may be far from `g`: this covers whole zones of directions,
including the rays `σ → ±∞`. -/
theorem exists_weighted_nonneg_of_margin (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (W : Finset S) (g : S → ℝ)
    {dlo dhi : S → ℝ} (hdlo : ∀ s ∈ W, 0 < dlo s) (hdhi : ∀ s ∈ W, 0 ≤ dhi s)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ > 0, ∀ (e x : S → ℝ) (lam : ℝ), 0 < lam → lam < δ →
      (∀ r r', cdeg W g (N.src r) < cdeg W g (N.src r') →
        cdeg W e (N.src r) + γ ≤ cdeg W e (N.src r')) →
      (∀ s ∈ W, lam ^ e s * dlo s ≤ x s ∧ x s ≤ lam ^ e s * dhi s) →
      (∀ s ∉ W, m ≤ x s ∧ x s ≤ M) →
        0 ≤ ∑ s ∈ W, g s * N.massActionField k x s := by
  obtain ⟨δ, hδ, hdom⟩ :=
    sum_weighted_massActionField_nonneg_of_dominant N hk W g hdlo hdhi hm hmM hγ
  refine ⟨δ, hδ, fun e x lam hlam hlamδ hmar hxW hxWc => ?_⟩
  by_cases hch : ∃ r, wΔ N W g r ≠ 0
  · obtain ⟨γ', hγ', r₀, hr₀, hgap⟩ := exists_gap_of_wr N hwr W g hch
    exact hdom e x lam hlam hlamδ hxW hxWc
      ⟨r₀, hr₀, fun r hr => hmar r₀ r (by linarith [hgap r hr])⟩
  · push Not at hch
    rw [sum_weighted_massActionField_eq]
    simp [hch]

/-- Weights by the three species groups of an edge with cone generators `d₁, d₂`: `b` where
`d₁ = 0` (the species proportional to `v`), `a` where `d₂ = 0 ≠ d₁` (proportional to `u`),
`c` elsewhere. -/
noncomputable def wt3 (d₁ d₂ : S → ℝ) (a b c : ℝ) : S → ℝ := fun s =>
  if d₁ s = 0 then b else if d₂ s = 0 then a else c

/-- `W`-degree of a complex on the species where `d₂ = 0 ≠ d₁`. -/
noncomputable def degA (W : Finset S) (d₁ d₂ : S → ℝ) (y : S → ℕ) : ℝ :=
  ∑ s ∈ W, if d₁ s = 0 then 0 else if d₂ s = 0 then (y s : ℝ) else 0

/-- `W`-degree of a complex on the species where `d₁ = 0`. -/
noncomputable def degB (W : Finset S) (d₁ : S → ℝ) (y : S → ℕ) : ℝ :=
  ∑ s ∈ W, if d₁ s = 0 then (y s : ℝ) else 0

/-- `W`-degree of a complex on the species where `d₁ ≠ 0` and `d₂ ≠ 0`. -/
noncomputable def degC (W : Finset S) (d₁ d₂ : S → ℝ) (y : S → ℕ) : ℝ :=
  ∑ s ∈ W, if d₁ s = 0 then 0 else if d₂ s = 0 then 0 else (y s : ℝ)

omit [Fintype S] [Fintype ρ] in
theorem cdeg_wt3 (W : Finset S) (d₁ d₂ : S → ℝ) (a b c : ℝ) (y : S → ℕ) :
    cdeg W (wt3 d₁ d₂ a b c) y =
      a * degA W d₁ d₂ y + b * degB W d₁ y + c * degC W d₁ d₂ y := by
  simp only [cdeg, wt3, degA, degB, degC, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun s _ => ?_
  split_ifs <;> ring

omit [Fintype S] [Fintype ρ] in
theorem degA_nonneg (W : Finset S) (d₁ d₂ : S → ℝ) (y : S → ℕ) : 0 ≤ degA W d₁ d₂ y :=
  Finset.sum_nonneg fun s _ => by split_ifs <;> positivity

omit [Fintype S] [Fintype ρ] in
theorem degB_nonneg (W : Finset S) (d₁ : S → ℝ) (y : S → ℕ) : 0 ≤ degB W d₁ y :=
  Finset.sum_nonneg fun s _ => by split_ifs <;> positivity

/-- The weights of the direction `σ`. -/
noncomputable def dirWt (d₁ d₂ : S → ℝ) (σ : ℝ) : S → ℝ :=
  wt3 d₁ d₂ (1 + max (-σ) 0) (1 + max σ 0) 1

omit [Fintype S] [Fintype ρ] in
theorem cdeg_dirWt (W : Finset S) (d₁ d₂ : S → ℝ) (σ : ℝ) (y : S → ℕ) :
    cdeg W (dirWt d₁ d₂ σ) y =
      dirDeg (degA W d₁ d₂ y) (degB W d₁ y) (degC W d₁ d₂ y) σ := by
  rw [dirWt, cdeg_wt3, dirDeg]
  ring

/-- The direction of a state with cone coordinates `u, v`: with `lam = u + v`, `u = lam ^ α`,
`v = lam ^ β`, it is `β - α`. -/
noncomputable def dirOf (u v : ℝ) : ℝ := Real.log (u / v) / Real.log (1 / (u + v))

/-- **Exponents of a state.** For `u, v > 0` with `lam = u + v < 1`, the exponents
`α = log u / log lam`, `β = log v / log lam` (so `u = lam ^ α`, `v = lam ^ β`) are within
`log 2 / log (1 / lam)` of `1 + max (-σ) 0` and `1 + max σ 0`, where `σ = dirOf u v = β - α`. -/
theorem exponents_near {u v : ℝ} (hu : 0 < u) (hv : 0 < v) (hlam : u + v < 1) :
    let lam := u + v
    let α := Real.log u / Real.log lam
    let β := Real.log v / Real.log lam
    lam ^ α = u ∧ lam ^ β = v ∧ dirOf u v = β - α ∧
      0 ≤ α - (1 + max (-dirOf u v) 0) ∧
      α - (1 + max (-dirOf u v) 0) ≤ Real.log 2 / Real.log (1 / lam) ∧
      0 ≤ β - (1 + max (dirOf u v) 0) ∧
      β - (1 + max (dirOf u v) 0) ≤ Real.log 2 / Real.log (1 / lam) ∧
      α - (1 + max (-dirOf u v) 0) = β - (1 + max (dirOf u v) 0) := by
  intro lam α β
  have hl0 : 0 < lam := add_pos hu hv
  have hlog : Real.log lam < 0 := Real.log_neg hl0 hlam
  have hinv : Real.log (1 / lam) = -Real.log lam := by rw [one_div, Real.log_inv]
  have hpow : ∀ w : ℝ, 0 < w → lam ^ (Real.log w / Real.log lam) = w := fun w hw => by
    rw [Real.rpow_def_of_pos hl0, mul_div_cancel₀ _ hlog.ne, Real.exp_log hw]
  have hdir : dirOf u v = β - α := by
    simp only [dirOf, α, β, lam]
    rw [Real.log_div hu.ne' hv.ne', hinv]
    field_simp
    ring
  have hα1 : 1 ≤ α := by
    rw [le_div_iff_of_neg hlog, one_mul]
    exact Real.log_le_log hu (by simp only [lam]; linarith)
  have hβ1 : 1 ≤ β := by
    rw [le_div_iff_of_neg hlog, one_mul]
    exact Real.log_le_log hv (by simp only [lam]; linarith)
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hε : ∀ w : ℝ, 0 < w → lam / 2 ≤ w →
      Real.log w / Real.log lam - 1 ≤ Real.log 2 / Real.log (1 / lam) := fun w hw hw2 => by
    have h1 : Real.log lam - Real.log 2 ≤ Real.log w := by
      rw [← Real.log_div hl0.ne' two_ne_zero]
      exact Real.log_le_log (by positivity) hw2
    rw [hinv, div_sub_one hlog.ne, show (Real.log w - Real.log lam) / Real.log lam =
      (Real.log lam - Real.log w) / -Real.log lam by field_simp; ring]
    exact div_le_div_of_nonneg_right (by linarith) (by linarith)
  refine ⟨hpow u hu, hpow v hv, hdir, ?_⟩
  rw [hdir]
  rcases le_total α β with hab | hab
  · have hσ : 0 ≤ β - α := by linarith
    rw [max_eq_right (by linarith : -(β - α) ≤ 0), max_eq_left hσ]
    have hvu : Real.log v ≤ Real.log u := (div_le_div_right_of_neg hlog).1 hab
    have hvu' : v ≤ u := (Real.log_le_log_iff hv hu).1 hvu
    have := hε u hu (by simp only [lam]; linarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩
  · have hσ : β - α ≤ 0 := by linarith
    rw [max_eq_left (by linarith : 0 ≤ -(β - α)), max_eq_right hσ]
    have huv : Real.log u ≤ Real.log v := (div_le_div_right_of_neg hlog).1 hab
    have huv' : u ≤ v := (Real.log_le_log_iff hu hv).1 huv
    have := hε v hv (by simp only [lam]; linarith)
    refine ⟨by linarith, by linarith, by linarith, by linarith, by ring⟩

/-- **Step b', all directions.** Near a codimension-two face with cone generators `d₁, d₂ ≥ 0`
(no species of `W` killed by both), for a weakly reversible network with positive rate constants
there are breakpoints `b 0 < ⋯ < b n` (`0` among them) and `δ > 0` such that the weighted mass
`∑_{s ∈ W} dirWt d₁ d₂ (b i) s * x_s` is nondecreasing at every state with `x_W = u d₁ + v d₂`
(`u, v > 0`, `u + v < δ`), species off `W` in `[m, M]`, and direction `dirOf u v` in the zone of
`b i`: between the quarter points towards the neighbouring breakpoints, unbounded at the two
ends. So finitely many weighted masses, ordered along the directions, cover every state near
the face, the rays `σ → ±∞` included. -/
theorem exists_direction_chain (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) (W : Finset S) {d₁ d₂ : S → ℝ}
    (hd₁ : ∀ s ∈ W, 0 ≤ d₁ s) (hd₂ : ∀ s ∈ W, 0 ≤ d₂ s) (hd : ∀ s ∈ W, 0 < d₁ s + d₂ s)
    {m M : ℝ} (hm : 0 < m) (hmM : m ≤ M) :
    ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ, StrictMono b ∧ (∃ i, b i = 0) ∧ ∃ δ > 0,
      ∀ (i : Fin (n + 1)) (x : S → ℝ) (u v : ℝ), 0 < u → 0 < v → u + v < δ →
        (∀ s ∈ W, x s = u * d₁ s + v * d₂ s) → (∀ s ∉ W, m ≤ x s ∧ x s ≤ M) →
        (∀ j : Fin (n + 1), j.val + 1 = i.val → (3 * b j + b i) / 4 ≤ dirOf u v) →
        (∀ j : Fin (n + 1), i.val + 1 = j.val → dirOf u v ≤ (b i + 3 * b j) / 4) →
          0 ≤ ∑ s ∈ W, dirWt d₁ d₂ (b i) s * N.massActionField k x s := by
  classical
  obtain ⟨n, b, hb, hb0, γ, hγ, hchain⟩ := exists_breakpoint_chain
    (fun r => degA W d₁ d₂ (N.src r)) (fun r => degB W d₁ (N.src r))
    (fun r => degC W d₁ d₂ (N.src r))
  -- fixed state bounds on `W`
  let dlo : S → ℝ := fun s =>
    if d₁ s = 0 then d₂ s else if d₂ s = 0 then d₁ s else min (d₁ s) (d₂ s)
  let dhi : S → ℝ := fun s => d₁ s + d₂ s
  have hdlo : ∀ s ∈ W, 0 < dlo s := fun s hs => by
    simp only [dlo]
    have h1 := hd₁ s hs
    have h2 := hd₂ s hs
    have h3 := hd s hs
    split_ifs with ha hb'
    · linarith
    · linarith
    · exact lt_min (lt_of_le_of_ne h1 (Ne.symm ha)) (lt_of_le_of_ne h2 (Ne.symm hb'))
  have hdhi : ∀ s ∈ W, 0 ≤ dhi s := fun s hs => add_nonneg (hd₁ s hs) (hd₂ s hs)
  have hval := fun i : Fin (n + 1) => exists_weighted_nonneg_of_margin N hwr hk W
    (dirWt d₁ d₂ (b i)) hdlo hdhi hm hmM (half_pos hγ)
  choose δi hδi hvalid using hval
  obtain ⟨δ₀, hδ₀, hδ₀le⟩ := exists_pos_le_forall δi hδi
  -- size of the source degrees
  set Dm : ℝ := ∑ r, (degA W d₁ d₂ (N.src r) + degB W d₁ (N.src r)) + 1 with hDm
  have hDm0 : 0 < Dm := by
    have : 0 ≤ ∑ r, (degA W d₁ d₂ (N.src r) + degB W d₁ (N.src r)) :=
      Finset.sum_nonneg fun r _ => add_nonneg (degA_nonneg _ _ _ _) (degB_nonneg _ _ _)
    linarith
  have hDmr : ∀ r, degA W d₁ d₂ (N.src r) + degB W d₁ (N.src r) ≤ Dm := fun r => by
    have := Finset.single_le_sum (f := fun r => degA W d₁ d₂ (N.src r) + degB W d₁ (N.src r))
      (fun r _ => add_nonneg (degA_nonneg _ _ _ _) (degB_nonneg _ _ _)) (Finset.mem_univ r)
    linarith
  set η : ℝ := γ / (4 * Dm) with hη
  have hη0 : 0 < η := by positivity
  have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨n, b, hb, hb0, min δ₀ (min (1 / 2) (Real.exp (-(Real.log 2 / η)))),
    lt_min hδ₀ (lt_min (by norm_num) (Real.exp_pos _)),
    fun i x u v hu hv hδ hxW hxWc hlo hhi => ?_⟩
  set lam := u + v with hlamdef
  have hl0 : 0 < lam := add_pos hu hv
  have hl1 : lam < 1 := by
    have := (lt_min_iff.1 (lt_min_iff.1 hδ).2).1
    linarith
  obtain ⟨hα, hβ, hdir, hA0, hA1, hB0, hB1, hAB⟩ := exponents_near hu hv hl1
  set α := Real.log u / Real.log lam
  set β := Real.log v / Real.log lam
  set σ := dirOf u v
  -- the error `log 2 / log (1 / lam)` is below `η`
  have hεη : Real.log 2 / Real.log (1 / lam) < η := by
    have h1 : Real.log lam < -(Real.log 2 / η) := by
      have := (lt_min_iff.1 (lt_min_iff.1 hδ).2).2
      rw [← Real.log_exp (-(Real.log 2 / η))]
      exact Real.log_lt_log hl0 this
    have h2 : Real.log (1 / lam) = -Real.log lam := by rw [one_div, Real.log_inv]
    have h3 : Real.log 2 / η < Real.log (1 / lam) := by linarith
    rw [div_lt_iff₀ (by linarith [div_pos hl2 hη0] : (0 : ℝ) < Real.log (1 / lam))]
    rw [div_lt_iff₀ hη0] at h3
    linarith
  -- the exponents of the state, and their degrees against `dirDeg`
  let e : S → ℝ := wt3 d₁ d₂ α β 1
  have herr : ∀ r, |cdeg W e (N.src r) - dirDeg (degA W d₁ d₂ (N.src r))
      (degB W d₁ (N.src r)) (degC W d₁ d₂ (N.src r)) σ| ≤ γ / 4 := fun r => by
    have hAr := degA_nonneg W d₁ d₂ (N.src r)
    have hBr := degB_nonneg W d₁ (N.src r)
    have hDr := hDmr r
    have hcd : cdeg W e (N.src r) - dirDeg (degA W d₁ d₂ (N.src r)) (degB W d₁ (N.src r))
        (degC W d₁ d₂ (N.src r)) σ = (α - (1 + max (-σ) 0)) *
          (degA W d₁ d₂ (N.src r) + degB W d₁ (N.src r)) := by
      simp only [e]
      rw [cdeg_wt3, dirDeg]
      linear_combination (-degB W d₁ (N.src r)) * hAB
    rw [hcd, abs_mul, abs_of_nonneg hA0, abs_of_nonneg (add_nonneg hAr hBr)]
    have h4 : η * Dm = γ / 4 := by
      rw [hη]
      field_simp
    calc (α - (1 + max (-σ) 0)) * (degA W d₁ d₂ (N.src r) + degB W d₁ (N.src r))
        ≤ η * Dm := mul_le_mul (hA1.trans hεη.le) hDr (add_nonneg hAr hBr) hη0.le
      _ = γ / 4 := h4
  -- the state bounds on `W`
  have hxb : ∀ s ∈ W, lam ^ e s * dlo s ≤ x s ∧ x s ≤ lam ^ e s * dhi s := fun s hs => by
    simp only [e, wt3, dlo, dhi]
    rw [hxW s hs]
    have h1 := hd₁ s hs
    have h2 := hd₂ s hs
    split_ifs with ha hb'
    · rw [hβ, ha]
      constructor <;> nlinarith
    · rw [hα, hb']
      constructor <;> nlinarith
    · rw [Real.rpow_one]
      have hm1 := min_le_left (d₁ s) (d₂ s)
      have hm2 := min_le_right (d₁ s) (d₂ s)
      constructor <;> nlinarith
  have hlamδ : lam < δi i := (lt_min_iff.1 hδ).1.trans_le (hδ₀le i)
  refine hvalid i e x lam hl0 hlamδ (fun r r' hrr' => ?_) hxb hxWc
  rw [cdeg_dirWt, cdeg_dirWt] at hrr'
  have h1 := hchain i σ hlo hhi r r' hrr'
  have h2 := abs_le.1 (herr r)
  have h3 := abs_le.1 (herr r')
  linarith [h2.2, h3.1]


/-! ### Section 11: The min chain and edge repulsion (steps c and d)

Cone coordinates now come with a zero of each generator (`exists_cone_generators`, for a cone that
is not interior), so both species groups `d₁ = 0` and `d₂ = 0` are nonempty and the weighted mass
of the breakpoint `b i` is
`chainFun b c₁ c₂ i u v = (1 + max (-b i) 0 c₂) u + (1 + max (b i) 0 c₁) v` with `c₁, c₂ > 0`
(`sum_dirWt_mul`). Step c (`exists_min_chain`, pure): increasing functions
`G i = id - ∑ a_j (·) ^ p_j` (one convex correction per breakpoint between `0` and `b i`, exponents
`1 + |midpoint|`) such that, near the face, `G i ∘ chainFun i` can be the minimum of the family
only when the direction `dirOf u v` lies in the zone of `b i`; only adjacent breakpoints are ever
compared (`pair_bounds`, `dirOf_le_of_rpow_le`, `exists_le_dirOf`). Step d
(`transverseRepulsive_of_edge`): along a solution the minimum `L` is glued by `le_of_min_family`
(each active `G i ∘ ℓ_i` has nonnegative derivative by `exists_direction_chain`), and
`λ / 2 ≤ L ≤ λ` for the transverse mass `λ`, so `τ = 1 / 2`. Hence `EdgeRepulsion` holds for every
weakly reversible network (`edgeRepulsion_of_isWeaklyReversible`) and the dimension-three results
of Section 7 hold without it (Section 12). -/


theorem dirOf_swap (u v : ℝ) : dirOf v u = -dirOf u v := by
  simp only [dirOf]
  rw [add_comm v u, ← inv_div u v, Real.log_inv, neg_div]

theorem dirOf_le_of_rpow_le {u v p : ℝ} (hu : 0 < u) (hv : 0 < v) (hl : u + v < 1)
    (hp : (u + v) ^ p ≤ v) : dirOf u v ≤ p - 1 := by
  have hl0 : 0 < u + v := add_pos hu hv
  have hlog : Real.log (u + v) < 0 := Real.log_neg hl0 hl
  have hpos : 0 < Real.log (1 / (u + v)) := by rw [one_div, Real.log_inv]; linarith
  rw [dirOf, div_le_iff₀ hpos, one_div, Real.log_inv, Real.log_div hu.ne' hv.ne']
  have h1 : Real.log u ≤ Real.log (u + v) := Real.log_le_log hu (by linarith)
  have h2 : p * Real.log (u + v) ≤ Real.log v := by
    rw [← Real.log_rpow hl0]; exact Real.log_le_log (by positivity) hp
  nlinarith

theorem exists_le_dirOf {C θ ε : ℝ} (hC : 0 < C) (hθ : 0 < θ) (hε : 0 < ε) :
    ∃ l₀ > 0, ∀ p u v : ℝ, 1 + θ ≤ p → 0 < u → 0 < v → u + v < l₀ →
      v ≤ C * (u + v) ^ p → p - 1 - ε ≤ dirOf u v := by
  have h1 : ∀ᶠ l in 𝓝[>] (0 : ℝ), C * l ^ θ < 1 / 2 := by
    have hc : Tendsto (fun l : ℝ => C * l ^ θ) (𝓝[>] 0) (𝓝 (C * 0 ^ θ)) :=
      ((Real.continuous_rpow_const hθ.le).tendsto 0).const_mul C |>.mono_left nhdsWithin_le_nhds
    rw [Real.zero_rpow hθ.ne', mul_zero] at hc
    exact hc.eventually (gt_mem_nhds (by norm_num))
  have h2 : ∀ᶠ l in 𝓝[>] (0 : ℝ), Real.log l < -(|Real.log (2 * C)| / ε) :=
    Real.tendsto_log_nhdsGT_zero.eventually (eventually_lt_atBot _)
  have h3 : ∀ᶠ l in 𝓝[>] (0 : ℝ), l < 1 := nhdsWithin_le_nhds (gt_mem_nhds one_pos)
  obtain ⟨l₀, hl₀, hsub⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 (h1.and (h2.and h3))
  refine ⟨l₀, hl₀, fun p u v hp hu hv hl hvC => ?_⟩
  set l := u + v with hldef
  have hl0 : 0 < l := add_pos hu hv
  obtain ⟨hA, hB, hC1⟩ := hsub ⟨hl0, hl⟩
  have hlog : Real.log l < 0 := Real.log_neg hl0 hC1
  -- `v ≤ l / 2`
  have hsplit : l ^ p = l ^ θ * l ^ (p - θ) := by
    rw [← Real.rpow_add hl0]; ring_nf
  have hle1 : l ^ (p - θ) ≤ l := by
    have := Real.rpow_le_rpow_of_exponent_ge hl0 hC1.le (show (1 : ℝ) ≤ p - θ by linarith)
    rwa [Real.rpow_one] at this
  have hθpos : 0 ≤ l ^ (p - θ) := by positivity
  have hv2 : v ≤ l / 2 := by
    calc v ≤ C * l ^ p := hvC
      _ = (C * l ^ θ) * l ^ (p - θ) := by rw [hsplit]; ring
      _ ≤ (1 / 2) * l := mul_le_mul hA.le hle1 hθpos (by norm_num)
      _ = l / 2 := by ring
  have hu2 : l / 2 ≤ u := by linarith
  have hpos : 0 < Real.log (1 / l) := by rw [one_div, Real.log_inv]; linarith
  rw [dirOf, le_div_iff₀ hpos, one_div, Real.log_inv, Real.log_div hu.ne' hv.ne']
  have hlu : Real.log l - Real.log 2 ≤ Real.log u := by
    rw [← Real.log_div hl0.ne' two_ne_zero]; exact Real.log_le_log (by positivity) hu2
  have hlv : Real.log v ≤ Real.log C + p * Real.log l := by
    rw [← Real.log_rpow hl0, ← Real.log_mul hC.ne' (by positivity)]
    exact Real.log_le_log hv hvC
  have h2C : Real.log (2 * C) = Real.log 2 + Real.log C := Real.log_mul two_ne_zero hC.ne'
  have hε' : |Real.log (2 * C)| ≤ ε * -Real.log l := by
    have := (lt_neg.1 hB)
    rw [div_lt_iff₀ hε] at this
    linarith
  have := le_abs_self (Real.log (2 * C))
  nlinarith

/-- A finite sum of convex power corrections `∑ a_k t ^ p_k` (`a_k ≥ 0`, `p_k > 1`). -/
noncomputable def corrF {ι : Type*} (J : Finset ι) (a p : ι → ℝ) (t : ℝ) : ℝ :=
  ∑ k ∈ J, a k * t ^ p k

theorem exists_corr_lip {ι : Type*} (J : Finset ι) (a p : ι → ℝ) (ha : ∀ k ∈ J, 0 ≤ a k)
    (hp : ∀ k ∈ J, 1 < p k) :
    ∃ t₀ > 0, (∀ t, HasDerivAt (corrF J a p) (∑ k ∈ J, a k * (p k * t ^ (p k - 1))) t) ∧
      (∀ t, 0 ≤ t → t < t₀ → ∑ k ∈ J, a k * (p k * t ^ (p k - 1)) ≤ 1 / 2) ∧
      ∀ s t, 0 ≤ s → s ≤ t → t < t₀ →
        0 ≤ corrF J a p t - corrF J a p s ∧ corrF J a p t - corrF J a p s ≤ (t - s) / 2 := by
  set D : ℝ → ℝ := fun t => ∑ k ∈ J, a k * (p k * t ^ (p k - 1)) with hDdef
  have hder : ∀ t, HasDerivAt (corrF J a p) (D t) t := fun t => by
    have : HasDerivAt (fun t => ∑ k ∈ J, a k * t ^ p k) (D t) t :=
      HasDerivAt.fun_sum fun k hk =>
        (Real.hasDerivAt_rpow_const (Or.inr (hp k hk).le)).const_mul (a k)
    exact this
  have hDc : Continuous D := continuous_finsetSum _ fun k hk =>
    continuous_const.mul (continuous_const.mul
      (Real.continuous_rpow_const (by linarith [hp k hk])))
  have hD0 : D 0 = 0 := by
    simp only [hDdef]
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Real.zero_rpow (by linarith [hp k hk]), mul_zero, mul_zero]
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), D t < 1 / 2 :=
    (hDc.tendsto 0).eventually (gt_mem_nhds (by rw [hD0]; norm_num))
  obtain ⟨t₀, ht₀, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hDt : ∀ t, 0 ≤ t → t < t₀ → D t ≤ 1 / 2 := fun t h0 h1 =>
    (hball (by rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]; exact h1)).le
  have hDnn : ∀ t, 0 ≤ t → 0 ≤ D t := fun t ht =>
    Finset.sum_nonneg fun k hk => mul_nonneg (ha k hk)
      (mul_nonneg (by linarith [hp k hk]) (Real.rpow_nonneg ht _))
  refine ⟨t₀, ht₀, hder, hDt, fun s t hs hst ht => ?_⟩
  have hsub : ∀ y ∈ interior (Icc s t), 0 ≤ y ∧ y < t₀ := fun y hy => by
    rw [interior_Icc] at hy
    exact ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have hmono1 : MonotoneOn (corrF J a p) (Icc s t) :=
    monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun y _ => (hder y).continuousAt.continuousWithinAt)
      (fun y _ => (hder y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hder y).deriv]; exact hDnn y (hsub y hy).1)
  have hmono2 : MonotoneOn (fun y => y / 2 - corrF J a p y) (Icc s t) := by
    have hd2 : ∀ y, HasDerivAt (fun y => y / 2 - corrF J a p y) (1 / 2 - D y) y := fun y =>
      ((hasDerivAt_id y).div_const 2).sub (hder y)
    exact monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun y _ => (hd2 y).continuousAt.continuousWithinAt)
      (fun y _ => (hd2 y).differentiableAt.differentiableWithinAt)
      (fun y hy => by
        rw [(hd2 y).deriv]
        have := hDt y (hsub y hy).1 (hsub y hy).2
        linarith)
  have hsI : s ∈ Icc s t := ⟨le_rfl, hst⟩
  have htI : t ∈ Icc s t := ⟨hst, le_rfl⟩
  have e1 := hmono1 hsI htI hst
  have e2 := hmono2 hsI htI hst
  simp only at e2
  constructor <;> linarith

theorem corrF_zero {ι : Type*} (J : Finset ι) (a p : ι → ℝ) (hp : ∀ k ∈ J, 1 < p k) :
    corrF J a p 0 = 0 :=
  Finset.sum_eq_zero fun k hk => by rw [Real.zero_rpow (by linarith [hp k hk]), mul_zero]

/-- **Adjacent comparison.** With `G = id - c` and `c` `1/2`-Lipschitz increasing on `[0, t₀)`,
if `hi - lo = a w` (`a > 0`, `w ≥ 0`), the function `G - a (·) ^ p` at `hi` is below `G lo` only
when `w ≤ 2 hi ^ p`, and above it only when `hi ^ p ≤ w`. -/
theorem pair_bounds {c : ℝ → ℝ} {t₀ lo hi a w p : ℝ}
    (hc : ∀ s t, 0 ≤ s → s ≤ t → t < t₀ → 0 ≤ c t - c s ∧ c t - c s ≤ (t - s) / 2)
    (hlo : 0 ≤ lo) (hhi : hi < t₀) (hdiff : hi - lo = a * w) (ha : 0 < a) (hw : 0 ≤ w) :
    (hi - c hi - a * hi ^ p ≤ lo - c lo → w ≤ 2 * hi ^ p) ∧
      (lo - c lo ≤ hi - c hi - a * hi ^ p → hi ^ p ≤ w) := by
  have hle : lo ≤ hi := by nlinarith
  obtain ⟨h1, h2⟩ := hc lo hi hlo hle hhi
  constructor
  · intro h
    refine le_of_mul_le_mul_left (?_ : a * w ≤ a * (2 * hi ^ p)) ha
    nlinarith
  · intro h
    exact le_of_mul_le_mul_left (by nlinarith : a * hi ^ p ≤ a * w) ha

/-- The weighted mass of the breakpoint `b i` in cone coordinates: `u`, `v` weighted by
`1 + max (-b i) 0 * c₂` and `1 + max (b i) 0 * c₁`. -/
noncomputable def chainFun {n : ℕ} (b : Fin (n + 1) → ℝ) (c₁ c₂ : ℝ) (i : Fin (n + 1))
    (u v : ℝ) : ℝ :=
  (1 + max (-b i) 0 * c₂) * u + (1 + max (b i) 0 * c₁) * v

theorem exists_min_chain {n : ℕ} (b : Fin (n + 1) → ℝ) (hb : StrictMono b) {z : Fin (n + 1)}
    (hbz : b z = 0) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) :
    ∃ (G G' : Fin (n + 1) → ℝ → ℝ) (l₀ : ℝ), 0 < l₀ ∧ (∀ i y, HasDerivAt (G i) (G' i y) y) ∧
      (∀ y, G z y = y) ∧ ∀ u v : ℝ, 0 < u → 0 < v → u + v < l₀ →
        (∀ i, 0 < G' i (chainFun b c₁ c₂ i u v) ∧
          (u + v) / 2 ≤ G i (chainFun b c₁ c₂ i u v)) ∧
        ∀ i j : Fin (n + 1), j.val + 1 = i.val →
          (G i (chainFun b c₁ c₂ i u v) ≤ G j (chainFun b c₁ c₂ j u v) →
            (3 * b j + b i) / 4 ≤ dirOf u v) ∧
          (G j (chainFun b c₁ c₂ j u v) ≤ G i (chainFun b c₁ c₂ i u v) →
            dirOf u v ≤ (b j + 3 * b i) / 4) := by
  classical
  let pr : Fin (n + 1) → Fin (n + 1) := fun k => ⟨k.val - 1, by omega⟩
  let sc : Fin (n + 1) → Fin (n + 1) := fun k => ⟨min (k.val + 1) n, by omega⟩
  let J : Fin (n + 1) → Finset (Fin (n + 1)) := fun i =>
    univ.filter fun k => (z < k ∧ k ≤ i) ∨ (i ≤ k ∧ k < z)
  let aC : Fin (n + 1) → ℝ := fun k =>
    if z < k then c₁ * (b k - b (pr k)) else c₂ * (b (sc k) - b k)
  let pE : Fin (n + 1) → ℝ := fun k =>
    if z < k then 1 + (b (pr k) + b k) / 2 else 1 - (b k + b (sc k)) / 2
  have hJ : ∀ i, ∀ k ∈ J i, 0 ≤ aC k ∧ 1 < pE k := by
    intro i k hk
    simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rcases hk with ⟨hzk, -⟩ | ⟨-, hkz⟩
    · have hzk' := Fin.lt_def.1 hzk
      have h1 : z ≤ pr k := Fin.le_def.2 (by simp only [pr]; omega)
      have h2 : pr k < k := Fin.lt_def.2 (by simp only [pr]; omega)
      have e1 := hb.monotone h1
      have e2 := hb h2
      have e3 := hb hzk
      simp only [aC, pE, hzk, ↓reduceIte]
      constructor <;> nlinarith
    · have hnz : ¬ z < k := fun h => absurd (h.trans hkz) (lt_irrefl _)
      have hkz' := Fin.lt_def.1 hkz
      have hzn := z.isLt
      have h1 : sc k ≤ z := Fin.le_def.2 (by simp only [sc]; omega)
      have h2 : k < sc k := Fin.lt_def.2 (by simp only [sc]; omega)
      have e1 := hb.monotone h1
      have e2 := hb h2
      have e3 := hb hkz
      simp only [aC, pE, hnz, ↓reduceIte]
      constructor <;> nlinarith
  have hcorr := fun i => exists_corr_lip (J i) aC pE (fun k hk => (hJ i k hk).1)
    (fun k hk => (hJ i k hk).2)
  choose t0i ht0i hder hD hlip using hcorr
  obtain ⟨t₀, ht₀, ht₀le⟩ := exists_pos_le_forall t0i ht0i
  set Sb : ℝ := ∑ i, |b i| with hSb
  have hSb0 : 0 ≤ Sb := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hbS : ∀ i, |b i| ≤ Sb := fun i =>
    Finset.single_le_sum (f := fun i => |b i|) (fun i _ => abs_nonneg _) (Finset.mem_univ i)
  set K : ℝ := 1 + (c₁ + c₂) * Sb with hKdef
  have hK1 : 1 ≤ K := by
    have : 0 ≤ (c₁ + c₂) * Sb := mul_nonneg (by linarith) hSb0
    linarith
  have hchain_le : ∀ i u v, 0 ≤ u → 0 ≤ v → chainFun b c₁ c₂ i u v ≤ K * (u + v) := by
    intro i u v hu hv
    have m1 : max (-b i) 0 ≤ Sb := max_le ((neg_le_abs _).trans (hbS i)) hSb0
    have m2 : max (b i) 0 ≤ Sb := max_le ((le_abs_self _).trans (hbS i)) hSb0
    have e1 : max (-b i) 0 * c₂ * u ≤ Sb * c₂ * u :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m1 hc₂.le) hu
    have e2 : max (b i) 0 * c₁ * v ≤ Sb * c₁ * v :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right m2 hc₁.le) hv
    have e3 : 0 ≤ Sb * c₂ * v := by positivity
    have e4 : 0 ≤ Sb * c₁ * u := by positivity
    simp only [chainFun, hKdef]
    nlinarith
  have hchain_ge : ∀ i u v, 0 ≤ u → 0 ≤ v → u + v ≤ chainFun b c₁ c₂ i u v := by
    intro i u v hu hv
    have e1 : 0 ≤ max (-b i) 0 * c₂ * u :=
      mul_nonneg (mul_nonneg (le_max_right _ _) hc₂.le) hu
    have e2 : 0 ≤ max (b i) 0 * c₁ * v :=
      mul_nonneg (mul_nonneg (le_max_right _ _) hc₁.le) hv
    simp only [chainFun]
    nlinarith
  obtain ⟨γb, hγb, hγble⟩ := exists_pos_le_forall (ι := Fin (n + 1) × Fin (n + 1))
    (fun q => if q.1 < q.2 then b q.2 - b q.1 else 1)
    (fun q => by
      split_ifs with h
      · exact sub_pos.2 (hb h)
      · exact one_pos)
  have hgap : ∀ j i : Fin (n + 1), j < i → γb ≤ b i - b j := fun j i h => by
    have := hγble (j, i)
    simpa [h] using this
  set P : ℝ := 1 + Sb with hPdef
  obtain ⟨lB, hlB, hdirB⟩ := exists_le_dirOf (C := 2 * K ^ P) (θ := γb / 2) (ε := γb / 4)
    (by positivity) (by positivity) (by positivity)
  refine ⟨fun i y => y - corrF (J i) aC pE y,
    fun i y => 1 - ∑ k ∈ J i, aC k * (pE k * y ^ (pE k - 1)),
    min (t₀ / K) (min lB 1), lt_min (div_pos ht₀ (by linarith)) (lt_min hlB one_pos),
    fun i y => (hasDerivAt_id' y).sub (hder i y), fun y => ?_, fun u v hu hv hl => ?_⟩
  · have hJz : J z = ∅ := by
      ext k
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact absurd (h1.trans_le h2) (lt_irrefl _)
      · exact absurd (h1.trans_lt h2) (lt_irrefl _)
    simp [hJz, corrF]
  have hl0 : 0 < u + v := add_pos hu hv
  have hlt : u + v < t₀ / K := lt_of_lt_of_le hl (min_le_left _ _)
  have hlB' : u + v < lB := hl.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hl1 : u + v < 1 := hl.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hKl : K * (u + v) < t₀ := by
    rw [lt_div_iff₀ (by linarith)] at hlt
    linarith
  have hcf : ∀ i, u + v ≤ chainFun b c₁ c₂ i u v ∧ chainFun b c₁ c₂ i u v < t₀ := fun i =>
    ⟨hchain_ge i u v hu.le hv.le, (hchain_le i u v hu.le hv.le).trans_lt hKl⟩
  have hcp : ∀ i p, 0 ≤ p → p ≤ P →
      chainFun b c₁ c₂ i u v ^ p ≤ K ^ P * (u + v) ^ p := fun i p hp0 hpP =>
    calc chainFun b c₁ c₂ i u v ^ p ≤ (K * (u + v)) ^ p :=
          Real.rpow_le_rpow (by linarith [(hcf i).1]) (hchain_le i u v hu.le hv.le) hp0
      _ = K ^ p * (u + v) ^ p := Real.mul_rpow (by linarith) hl0.le
      _ ≤ K ^ P * (u + v) ^ p := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le hK1 hpP) (by positivity)
  refine ⟨fun i => ⟨?_, ?_⟩, fun i j hji => ?_⟩
  · have := hD i (chainFun b c₁ c₂ i u v) (by linarith [(hcf i).1])
      ((hcf i).2.trans_le (ht₀le i))
    simp only
    linarith
  · obtain ⟨e1, e2⟩ := hlip i 0 (chainFun b c₁ c₂ i u v) le_rfl (by linarith [(hcf i).1])
      ((hcf i).2.trans_le (ht₀le i))
    rw [corrF_zero _ _ _ (fun k hk => (hJ i k hk).2)] at e1 e2
    simp only
    linarith [(hcf i).1]
  have hji' : j < i := Fin.lt_def.2 (by omega)
  have hγ := hgap j i hji'
  have hbji := hb hji'
  have hAi := hbS i
  have hAj := hbS j
  have hai := le_abs_self (b i)
  have haj := le_abs_self (b j)
  have hni := neg_le_abs (b i)
  have hnj := neg_le_abs (b j)
  rcases (by omega : z.val ≤ j.val ∨ i.val ≤ z.val) with hzj | hiz
  · -- the side `σ ≥ 0`: `i` adds the correction
    have hzj' : z ≤ j := Fin.le_def.2 hzj
    have hzi : z < i := Fin.lt_def.2 (by omega)
    have hbj : 0 ≤ b j := hbz ▸ hb.monotone hzj'
    have hbi : 0 < b i := hbz ▸ hb hzi
    have hpr : pr i = j := Fin.ext (by simp only [pr]; omega)
    have haC : aC i = c₁ * (b i - b j) := by simp only [aC, hzi, ↓reduceIte, hpr]
    have hpE : pE i = 1 + (b j + b i) / 2 := by simp only [pE, hzi, ↓reduceIte, hpr]
    have hJi : J i = insert i (J j) := by
      ext k
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.le_def, Fin.ext_iff]
      omega
    have hiJ : i ∉ J j := by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
      omega
    have hGi : ∀ y, corrF (J i) aC pE y = aC i * y ^ pE i + corrF (J j) aC pE y := fun y => by
      simp only [corrF]
      rw [hJi, Finset.sum_insert hiJ]
    have hdiff : chainFun b c₁ c₂ i u v - chainFun b c₁ c₂ j u v = (c₁ * (b i - b j)) * v := by
      simp only [chainFun, max_eq_right (neg_nonpos.2 hbi.le), max_eq_right (neg_nonpos.2 hbj),
        max_eq_left hbi.le, max_eq_left hbj]
      ring
    obtain ⟨hP1, hP2⟩ := pair_bounds (c := corrF (J j) aC pE) (p := pE i) (hlip j)
      (by linarith [(hcf j).1]) ((hcf i).2.trans_le (ht₀le j)) hdiff
      (mul_pos hc₁ (by linarith)) hv.le
    have hp1 : 1 + γb / 2 ≤ pE i := by rw [hpE]; linarith
    have hpP : pE i ≤ P := by rw [hpE]; linarith
    constructor
    · intro h
      simp only [hGi, haC] at h
      have hv' := hP1 (by linarith)
      have := hdirB (pE i) u v hp1 hu hv hlB' (by linarith [hcp i (pE i) (by linarith) hpP])
      rw [hpE] at this
      linarith
    · intro h
      simp only [hGi, haC] at h
      have hv' := hP2 (by linarith)
      have h2 : (u + v) ^ pE i ≤ v :=
        le_trans (Real.rpow_le_rpow hl0.le (hcf i).1 (by linarith)) hv'
      have := dirOf_le_of_rpow_le hu hv hl1 h2
      rw [hpE] at this
      linarith
  · -- the side `σ ≤ 0`: `j` adds the correction
    have hiz' : i ≤ z := Fin.le_def.2 hiz
    have hjz : j < z := Fin.lt_def.2 (by omega)
    have hnz : ¬ z < j := fun h => absurd (h.trans hjz) (lt_irrefl _)
    have hbi : b i ≤ 0 := hbz ▸ hb.monotone hiz'
    have hbj : b j < 0 := hbz ▸ hb hjz
    have hzn := z.isLt
    have hsc : sc j = i := Fin.ext (by simp only [sc]; omega)
    have haC : aC j = c₂ * (b i - b j) := by simp only [aC, hnz, ↓reduceIte, hsc]
    have hpE : pE j = 1 - (b j + b i) / 2 := by simp only [pE, hnz, ↓reduceIte, hsc]
    have hJj : J j = insert j (J i) := by
      ext k
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.lt_def, Fin.le_def, Fin.ext_iff]
      omega
    have hjJ : j ∉ J i := by
      simp only [J, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def, Fin.le_def]
      omega
    have hGj : ∀ y, corrF (J j) aC pE y = aC j * y ^ pE j + corrF (J i) aC pE y := fun y => by
      simp only [corrF]
      rw [hJj, Finset.sum_insert hjJ]
    have hdiff : chainFun b c₁ c₂ j u v - chainFun b c₁ c₂ i u v = (c₂ * (b i - b j)) * u := by
      simp only [chainFun, max_eq_left (neg_nonneg.2 hbi), max_eq_left (neg_nonneg.2 hbj.le),
        max_eq_right hbi, max_eq_right hbj.le]
      ring
    obtain ⟨hP1, hP2⟩ := pair_bounds (c := corrF (J i) aC pE) (p := pE j) (hlip i)
      (by linarith [(hcf i).1]) ((hcf j).2.trans_le (ht₀le i)) hdiff
      (mul_pos hc₂ (by linarith)) hu.le
    have hp1 : 1 + γb / 2 ≤ pE j := by rw [hpE]; linarith
    have hpP : pE j ≤ P := by rw [hpE]; linarith
    constructor
    · intro h
      simp only [hGj, haC] at h
      have hu' := hP2 (by linarith)
      have h2 : (v + u) ^ pE j ≤ u := by
        rw [add_comm]
        exact le_trans (Real.rpow_le_rpow hl0.le (hcf j).1 (by linarith)) hu'
      have := dirOf_le_of_rpow_le hv hu (by linarith) h2
      rw [dirOf_swap, hpE] at this
      linarith
    · intro h
      simp only [hGj, haC] at h
      have hu' := hP1 (by linarith)
      have := hdirB (pE j) v u hp1 hv hu (by linarith)
        (by rw [add_comm v u]; linarith [hcp j (pE j) (by linarith) hpP])
      rw [dirOf_swap, hpE] at this
      linarith

omit [Fintype S] in
theorem dirWt_zero (d₁ d₂ : S → ℝ) : dirWt d₁ d₂ 0 = fun _ => 1 := by
  funext s
  simp [dirWt, wt3]

/-- Mass of `d₂` on the species where `d₁ = 0`. -/
noncomputable def cB (W : Finset S) (d₁ d₂ : S → ℝ) : ℝ :=
  ∑ s ∈ W, if d₁ s = 0 then d₂ s else 0

/-- Mass of `d₁` on the species where `d₂ = 0 ≠ d₁`. -/
noncomputable def cA (W : Finset S) (d₁ d₂ : S → ℝ) : ℝ :=
  ∑ s ∈ W, if d₁ s = 0 then 0 else if d₂ s = 0 then d₁ s else 0

omit [Fintype S] in
/-- The weighted mass of the direction `σ` in cone coordinates. -/
theorem sum_dirWt_mul {W : Finset S} {d₁ d₂ : S → ℝ} (h₁ : ∑ s ∈ W, d₁ s = 1)
    (h₂ : ∑ s ∈ W, d₂ s = 1) (σ : ℝ) {x : S → ℝ} {u v : ℝ}
    (hx : ∀ s ∈ W, x s = u * d₁ s + v * d₂ s) :
    ∑ s ∈ W, dirWt d₁ d₂ σ s * x s =
      (1 + max (-σ) 0 * cA W d₁ d₂) * u + (1 + max σ 0 * cB W d₁ d₂) * v := by
  have hpt : ∀ s ∈ W, dirWt d₁ d₂ σ s * x s = u * d₁ s + v * d₂ s +
      max σ 0 * v * (if d₁ s = 0 then d₂ s else 0) +
      max (-σ) 0 * u * (if d₁ s = 0 then 0 else if d₂ s = 0 then d₁ s else 0) := by
    intro s hs
    rw [hx s hs]
    simp only [dirWt, wt3]
    split_ifs with ha hb
    · rw [ha]; ring
    · rw [hb]; ring
    · ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, h₁, h₂, cA, cB]
  ring

/-- **Edge repulsion for boundary-cone edges (Pantea 2012, Lemma 6.1).** -/
theorem transverseRepulsive_of_edge (N : ReactionNetwork S ρ) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {W : Finset S}
    (hdim : Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) ≤ 2)
    (hnc : ¬ InteriorCone N W) : TransverseRepulsive N k W := by
  classical
  intro p hp m M hm hmM
  rcases W.eq_empty_or_nonempty with rfl | hW
  · exact ⟨1, one_pos, 1, one_pos, fun _ _ _ _ _ _ _ _ => by simp⟩
  by_cases hz : ∃ z : S → ℝ, (∀ s, 0 < z s) ∧ z - p ∈ N.stoichiometricSubspace
  swap
  · refine ⟨1, one_pos, 1, one_pos, fun x a b hab _ hV hpos _ => ?_⟩
    exact absurd ⟨x a, hpos a ⟨le_rfl, hab⟩, hV a ⟨le_rfl, hab⟩⟩ hz
  obtain ⟨z₀, hz₀, hz₀V⟩ := hz
  have hqW : ∀ s ∈ W, 0 < (z₀ - p) s := fun s hs => by simp [hp s hs, hz₀ s]
  obtain ⟨d₁, d₂, hd₁, hd₂, hsum₁, hsum₂, hspan, hzeros⟩ :=
    exists_cone_generators_of_finrank _ W hdim hW hz₀V hqW
  obtain ⟨⟨s₁, hs₁W, hs₁⟩, ⟨s₂, hs₂W, hs₂⟩⟩ := hzeros hnc
  have hd : ∀ s ∈ W, 0 < d₁ s + d₂ s := by
    intro s hs
    obtain ⟨u, v, -, -, -, hw⟩ := hspan _ hz₀V (fun s hs => (hqW s hs).le)
    by_contra hneg
    push Not at hneg
    have e1 : d₁ s = 0 := by linarith [hd₁ s hs, hd₂ s hs]
    have e2 : d₂ s = 0 := by linarith [hd₁ s hs, hd₂ s hs]
    have := hw s hs
    rw [e1, e2] at this
    linarith [hqW s hs]
  have hc₁ : 0 < cB W d₁ d₂ := by
    refine Finset.sum_pos' (fun s hs => ?_) ⟨s₁, hs₁W, ?_⟩
    · split_ifs
      · exact hd₂ s hs
      · exact le_rfl
    · have := hd s₁ hs₁W
      simp only [hs₁, ↓reduceIte]
      linarith
  have hc₂ : 0 < cA W d₁ d₂ := by
    refine Finset.sum_pos' (fun s hs => ?_) ⟨s₂, hs₂W, ?_⟩
    · split_ifs
      · exact le_rfl
      · exact hd₁ s hs
      · exact le_rfl
    · have := hd s₂ hs₂W
      rw [hs₂, add_zero] at this
      simp only [this.ne', hs₂, ↓reduceIte]
      exact this
  obtain ⟨n, b, hb, ⟨z, hbz⟩, δ₁, hδ₁, hchain⟩ :=
    exists_direction_chain N hwr hk W hd₁ hd₂ hd hm hmM
  obtain ⟨G, G', l₀, hl₀, hG, hGz, hmin⟩ := exists_min_chain b hb hbz hc₁ hc₂
  refine ⟨min δ₁ l₀, lt_min hδ₁ hl₀, 1 / 2, one_half_pos, fun x a₀ b₀ hab hx hV hpos hA => ?_⟩
  set lam : ℝ → ℝ := fun t => ∑ s ∈ W, x t s with hlamdef
  let ℓ : Fin (n + 1) → ℝ → ℝ := fun i t => ∑ s ∈ W, dirWt d₁ d₂ (b i) s * x t s
  let F : Fin (n + 1) → ℝ → ℝ := fun i t => G i (ℓ i t)
  let L : ℝ → ℝ := fun t => Finset.univ.inf' Finset.univ_nonempty (fun i => F i t)
  -- cone coordinates along the solution
  have hcone : ∀ t ∈ Icc a₀ b₀, ∃ u v : ℝ, 0 < u ∧ 0 < v ∧ u + v = lam t ∧
      ∀ s ∈ W, x t s = u * d₁ s + v * d₂ s := by
    intro t ht
    have hW' : ∀ s ∈ W, (x t - p) s = x t s := fun s hs => by simp [hp s hs]
    obtain ⟨u, v, hu, hv, huv, hw⟩ :=
      hspan _ (hV t ht) (fun s hs => by rw [hW' s hs]; exact (hpos t ht s).le)
    have hw' : ∀ s ∈ W, x t s = u * d₁ s + v * d₂ s := fun s hs => by
      rw [← hW' s hs]; exact hw s hs
    refine ⟨u, v, ?_, ?_, by rw [huv]; exact Finset.sum_congr rfl hW', hw'⟩
    · have h := hw' s₂ hs₂W
      rw [hs₂, mul_zero, add_zero] at h
      have := hpos t ht s₂
      rw [h] at this
      nlinarith [hd₁ s₂ hs₂W]
    · have h := hw' s₁ hs₁W
      rw [hs₁, mul_zero, zero_add] at h
      have := hpos t ht s₁
      rw [h] at this
      nlinarith [hd₂ s₁ hs₁W]
  have hℓ : ∀ t u v, (∀ s ∈ W, x t s = u * d₁ s + v * d₂ s) →
      ∀ i, ℓ i t = chainFun b (cB W d₁ d₂) (cA W d₁ d₂) i u v := fun t u v hxuv i => by
    simp only [ℓ]
    rw [sum_dirWt_mul hsum₁ hsum₂ (b i) hxuv]
    rfl
  have hℓz : ∀ t, ℓ z t = lam t := fun t => by
    simp only [ℓ, hbz, dirWt_zero, one_mul, hlamdef]
  have hxd : ∀ t ∈ Icc a₀ b₀, ∀ i, HasDerivAt (ℓ i)
      (∑ s ∈ W, dirWt d₁ d₂ (b i) s * N.massActionField k (x t) s) t := fun t ht i =>
    HasDerivAt.fun_sum fun s _ => (hasDerivAt_pi.1 (hx t ht) s).const_mul _
  have hFd : ∀ t ∈ Icc a₀ b₀, ∀ i, HasDerivAt (F i) (G' i (ℓ i t) *
      ∑ s ∈ W, dirWt d₁ d₂ (b i) s * N.massActionField k (x t) s) t := fun t ht i =>
    (hG i (ℓ i t)).comp t (hxd t ht i)
  have hLc : ∀ t ∈ Icc a₀ b₀, ContinuousAt L t := fun t ht =>
    ContinuousAt.finset_inf'_apply _ fun i _ => (hFd t ht i).continuousAt
  -- the glued function does not decrease
  have hkey : ∀ a' ∈ Ioo a₀ b₀, L a' ≤ L b₀ := by
    intro a' ha'
    have hsub : Icc a' b₀ ⊆ Icc a₀ b₀ := Icc_subset_Icc ha'.1.le le_rfl
    refine le_of_min_family (F := F) (F' := fun i t => G' i (ℓ i t) *
        ∑ s ∈ W, dirWt d₁ d₂ (b i) s * N.massActionField k (x t) s) ha'.2.le
      (fun t ht => (hLc t (hsub ht)).continuousWithinAt)
      (fun t ht => (hLc t (hsub (Ico_subset_Icc_self ht))).continuousWithinAt)
      (fun i t _ => Finset.inf'_le _ (Finset.mem_univ i))
      (fun t _ => by
        obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun i => F i t)
        exact ⟨i, hi.symm⟩)
      (fun i t ht => (hFd t (hsub (Ico_subset_Icc_self ht)) i).hasDerivWithinAt)
      (fun i t ht hact => ?_)
    have htI : t ∈ Ioo a₀ b₀ := ⟨ha'.1.trans_le ht.1, ht.2⟩
    have htC : t ∈ Icc a₀ b₀ := Ioo_subset_Icc_self htI
    obtain ⟨u, v, hu, hv, huv, hxuv⟩ := hcone t htC
    have hlam : u + v < min δ₁ l₀ := by rw [huv]; exact (hA t htI).2
    obtain ⟨hGpos, hzone⟩ := hmin u v hu hv (hlam.trans_le (min_le_right _ _))
    have hℓ' := hℓ t u v hxuv
    have hbelow : ∀ j, G i (chainFun b (cB W d₁ d₂) (cA W d₁ d₂) i u v) ≤
        G j (chainFun b (cB W d₁ d₂) (cA W d₁ d₂) j u v) := fun j => by
      have h : L t ≤ F j t := Finset.inf'_le (fun i => F i t) (Finset.mem_univ j)
      rw [← hact] at h
      simpa only [F, hℓ'] using h
    have hnn : 0 ≤ ∑ s ∈ W, dirWt d₁ d₂ (b i) s * N.massActionField k (x t) s :=
      hchain i (x t) u v hu hv (hlam.trans_le (min_le_left _ _)) hxuv
        (fun s hs => ⟨((hA t htI).1 s hs).1.le, ((hA t htI).1 s hs).2⟩)
        (fun j hj => (hzone i j hj).1 (hbelow j)) (fun j hj => (hzone j i hj).2 (hbelow j))
    exact mul_nonneg (by rw [hℓ' i]; exact (hGpos i).1.le) hnn
  have hLlo : ∀ t ∈ Ioo a₀ b₀, lam t / 2 ≤ L t := fun t ht => by
    obtain ⟨u, v, hu, hv, huv, hxuv⟩ := hcone t (Ioo_subset_Icc_self ht)
    obtain ⟨hGpos, -⟩ := hmin u v hu hv
      (by rw [huv]; exact (hA t ht).2.trans_le (min_le_right _ _))
    refine Finset.le_inf' _ _ fun i _ => ?_
    simp only [F]
    rw [hℓ t u v hxuv i, ← huv]
    exact (hGpos i).2
  have hLhi : L b₀ ≤ lam b₀ := by
    have := Finset.inf'_le (fun i => F i b₀) (Finset.mem_univ z)
    simpa only [F, hGz, hℓz] using this
  rcases hab.eq_or_lt with rfl | hlt
  · have : 0 ≤ lam a₀ := Finset.sum_nonneg fun s _ => (hpos a₀ ⟨le_rfl, le_rfl⟩ s).le
    linarith
  · have hcont : ContinuousAt lam a₀ :=
      (HasDerivAt.fun_sum fun s _ => hasDerivAt_pi.1 (hx a₀ ⟨le_rfl, hab⟩) s).continuousAt
    have htend : Tendsto (fun t => lam t / 2) (𝓝[>] a₀) (𝓝 (lam a₀ / 2)) :=
      (hcont.tendsto.div_const 2).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t in 𝓝[>] a₀, lam t / 2 ≤ lam b₀ := by
      filter_upwards [Ioo_mem_nhdsGT hlt] with t ht
      exact (hLlo t ht).trans ((hkey t ht).trans hLhi)
    have := le_of_tendsto htend hev
    linarith

/-- **Edge repulsion holds for every weakly reversible network** with positive rate constants. -/
theorem edgeRepulsion_of_isWeaklyReversible (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) : EdgeRepulsion N k :=
  fun _ h2 hnc => transverseRepulsive_of_edge N hwr hk h2.le hnc

/-! ### Section 12: Dimension three, unconditionally (Pantea 2012, Theorem 6.3) -/

/-- **Persistence (stoichiometric dimension `≤ 3`).** For a complex-balanced mass-action system
with positive rate constants whose stoichiometric subspace has dimension at most three, every
forward trajectory starting in the positive orthant stays uniformly away from the boundary. -/
theorem persistent_of_finrank_le_three_uncond (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 3)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s := by
  open Domains.Biology.Dynamics.AndersonSingleLinkageGAC in
  exact persistent_of_finrank_le_three N hdim hk (edgeRepulsion_of_isWeaklyReversible N
    (isWeaklyReversible_of_isComplexBalanced N hk hcstar hcb) hk) hcstar hcb hx hx0

/-- **Global Attractor Conjecture, stoichiometric dimension `≤ 3` (Pantea 2012, Theorem 6.3).**
For a complex-balanced mass-action system with positive rate constants whose stoichiometric
subspace has dimension at most three (any number of species and linkage classes), every forward
trajectory starting in the positive orthant converges to the positive equilibrium of its
stoichiometric compatibility class. -/
theorem tendsto_equilibrium_of_finrank_le_three_uncond (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 3)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s)
    {ceq : S → ℝ} (hceq : ∀ s, 0 < ceq s)
    (hclass : ceq - x 0 ∈ N.stoichiometricSubspace) (heq : N.massActionField k ceq = 0) :
    Tendsto x atTop (𝓝 ceq) :=
  tendsto_equilibrium_of_persistent N hk hcstar hcb hx hx0
    (persistent_of_finrank_le_three_uncond N hdim hk hcstar hcb hx hx0) hceq hclass heq

/-- **Global Attractor Conjecture in dimension `≤ 3` (existence, uniqueness, attraction).** -/
theorem globalAttractor_of_finrank_le_three (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 3)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {cstar : S → ℝ} (hcstar : ∀ s, 0 < cstar s) (hcb : N.IsComplexBalanced k cstar)
    {x₀ : S → ℝ} (hx₀ : ∀ s, 0 < x₀ s) :
    ∃! ceq : S → ℝ, (∀ s, 0 < ceq s) ∧ ceq - x₀ ∈ N.stoichiometricSubspace ∧
      N.massActionField k ceq = 0 ∧ N.IsComplexBalanced k ceq ∧
      ∀ x : ℝ → S → ℝ, x 0 = x₀ →
        (∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t) →
        Tendsto x atTop (𝓝 ceq) := by
  obtain ⟨ceq, ⟨hceq, hclass, heq⟩, huniq⟩ :=
    N.existsUnique_equilibrium_of_isComplexBalanced hk hcstar hcb hx₀
  refine ⟨ceq, ⟨hceq, hclass, heq,
    N.isComplexBalanced_of_massActionField_eq_zero hk hcstar hcb hceq heq,
    fun x hx0 hx => tendsto_equilibrium_of_finrank_le_three_uncond N hdim hk hcstar hcb hx
      (hx0 ▸ hx₀) hceq (hx0 ▸ hclass) heq⟩,
    fun y ⟨hy, hyClass, hyEq, _, _⟩ => huniq y ⟨hy, hyClass, hyEq⟩⟩

/-- **The Wanted statement** `tendsto_equilibrium_of_finrank_three` of
`WantedExt.Biology.Biophysics.LowDimensionalPersistenceWanted`, in its own form (dimension exactly
three, complex balance at some positive `c₀`, `IsPositiveTrajectory` unfolded). -/
theorem tendsto_equilibrium_of_finrank_three (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace = 3) (k : ρ → ℝ) (hk : ∀ r, 0 < k r)
    (hcb : ∃ c₀, (∀ s, 0 < c₀ s) ∧ N.IsComplexBalanced k c₀) (x : ℝ → S → ℝ)
    (hx : (∀ s, 0 < x 0 s) ∧ ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (c : S → ℝ) (hc : ∀ s, 0 < c s) (heq : N.massActionField k c = 0)
    (hclass : c - x 0 ∈ N.stoichiometricSubspace) :
    Tendsto x atTop (𝓝 c) := by
  obtain ⟨c₀, hc₀, hcb₀⟩ := hcb
  exact tendsto_equilibrium_of_finrank_le_three_uncond N hdim.le hk hc₀ hcb₀ hx.2 hx.1 hc
    hclass heq

/-! ### Section 13: Dimension two without complex balance (Pantea 2012, Theorem 5.1)

Complex balance entered the dimension-`≤ 2` argument in two places only: boundedness of the
trajectory, and the vertex case of `no_boundary_clusterPt_of_transverseRepulsive` (the
pseudo-Helmholtz drop). Here boundedness is a hypothesis, and the vertex case is not needed: when
the stoichiometric subspace has dimension at most two, the transverse rank `finrank (S|_W)` of
EVERY coordinate face is at most two, vertices included, and every such face is transversally
repulsive for a weakly reversible network (rank `≤ 1`: `transverseRepulsive_of_proportional`;
rank two: `transverseRepulsive_of_cone` or `transverseRepulsive_of_edge`). The exit argument of
Section 5 then runs for every face. -/

/-- **Every face of transverse rank `≤ 2` is transversally repulsive** for a weakly reversible
network with positive rate constants, whether or not some nonzero stoichiometric vector vanishes
on `W`. -/
theorem transverseRepulsive_of_finrank_map_le_two (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {W : Finset S}
    (hW : W.Nonempty)
    (hdim : Module.finrank ℝ (N.stoichiometricSubspace.map (restrictTo W)) ≤ 2) :
    TransverseRepulsive N k W := by
  by_cases hprop : ∃ u₀ : S → ℝ, ∀ w ∈ N.stoichiometricSubspace, ∃ μ : ℝ, ∀ s ∈ W,
      w s = μ * u₀ s
  · exact transverseRepulsive_of_proportional N hwr hk hW hprop
  · by_cases hcone : InteriorCone N W
    · exact transverseRepulsive_of_cone N hwr hk hcone
    · exact transverseRepulsive_of_edge N hwr hk hdim hcone

/-- **Stoichiometric dimension `≤ 2`: every coordinate face is transversally repulsive** for a
weakly reversible network with positive rate constants. -/
theorem transverseRepulsive_of_finrank_le_two (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 2) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r) {W : Finset S} (hW : W.Nonempty) :
    TransverseRepulsive N k W :=
  transverseRepulsive_of_finrank_map_le_two N hwr hk hW
    ((Submodule.finrank_map_le _ _).trans hdim)

/-- **No boundary ω-limit points, any dimension, without complex balance.** For a mass-action
system with positive rate constants in which every coordinate face `{x_W = 0}` (`W` nonempty) is
transversally repulsive, every cluster point (as `t → ∞`) of a forward trajectory that starts in
the positive orthant and is bounded above by `M` on `[0, ∞)` is positive. The proof is the exit
argument of `no_boundary_clusterPt_of_transverseRepulsive`, with the vertex case removed. -/
theorem no_boundary_clusterPt_of_forall_transverseRepulsive (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    (hrep : ∀ W : Finset S, W.Nonempty → TransverseRepulsive N k W)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {M : ℝ} (hM : 0 < M) (hle : ∀ t, 0 ≤ t → ∀ s, x t s ≤ M)
    {y : S → ℝ} (hy : MapClusterPt y atTop x) :
    ∀ s, 0 < y s := by
  classical
  have hpos₀ := Domains.Biology.Dynamics.AndersonSingleLinkageGAC.pos_of_pos_zero N
    (fun r => (hk r).le) hx hx0
  have hbdd : ∀ t, 0 ≤ t → ∀ s, 0 < x t s ∧ x t s ≤ M := fun t ht s =>
    ⟨hpos₀ t ht s, hle t ht s⟩
  have hpos : ∀ t, 0 ≤ t → ∀ s, 0 < x t s := fun t ht s => (hbdd t ht s).1
  set V := N.stoichiometricSubspace with hVdef
  let K : Set (S → ℝ) := Icc 0 (fun _ => M)
  have hK : IsCompact K := isCompact_Icc
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    ⟨fun s => (hpos t ht s).le, fun s => (hbdd t ht s).2⟩
  let Ω : Set (S → ℝ) := {z | MapClusterPt z atTop x}
  have hΩclosed : IsClosed Ω := isClosed_setOfPred_clusterPt
  have hΩK : ∀ z ∈ Ω, z ∈ K := fun z hz => mem_of_mapClusterPt isClosed_Icc hxK hz
  have hΩc : IsCompact Ω := hK.of_isClosed_subset hΩclosed hΩK
  have hΩnn : ∀ z ∈ Ω, ∀ s, 0 ≤ z s := fun z hz s => (hΩK z hz).1 s
  have hVclosed : IsClosed (V : Set (S → ℝ)) := V.isClosed_of_finiteDimensional
  have hxV : ∀ t, 0 ≤ t → x t - x 0 ∈ V := fun t ht => sub_mem_of_solution N k hx ht
  have hΩV : ∀ z ∈ Ω, z - x 0 ∈ V := fun z hz =>
    mem_of_mapClusterPt (F := {z | z - x 0 ∈ V})
      (hVclosed.preimage (continuous_id.sub continuous_const)) hxV hz
  by_contra hbad
  push Not at hbad
  obtain ⟨sb, hsb⟩ := hbad
  -- choose a boundary cluster point with a maximal zero set
  let 𝒲 : Finset (Finset S) := univ.filter fun W => W.Nonempty ∧ ∃ z ∈ Ω, ∀ s, z s = 0 ↔ s ∈ W
  have h𝒲y : univ.filter (fun s => y s = 0) ∈ 𝒲 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨sb, ?_⟩, y, hy, fun s => (by simp)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact le_antisymm hsb (hΩnn y hy sb)
  obtain ⟨W, hW𝒲, hWmax⟩ := Finset.exists_max_image 𝒲 Finset.card ⟨_, h𝒲y⟩
  obtain ⟨hWne, y₀, hy₀Ω, hy₀W⟩ := (Finset.mem_filter.1 hW𝒲).2
  have hmaxC : ∀ z ∈ Ω, (∀ s ∈ W, z s = 0) → ∀ s ∉ W, 0 < z s := by
    intro z hz hzW s hs
    by_contra hle
    have hzs : z s = 0 := le_antisymm (not_lt.1 hle) (hΩnn z hz s)
    let W' : Finset S := univ.filter fun s => z s = 0
    have hW' : W' ∈ 𝒲 := Finset.mem_filter.2 ⟨Finset.mem_univ _,
      ⟨s, by simp [W', hzs]⟩, z, hz, fun s => (by simp [W'])⟩
    have hsub : W ⊂ W' := by
      refine Finset.ssubset_iff_subset_ne.2 ⟨fun s' hs' => by simp [W', hzW s' hs'], ?_⟩
      intro heq
      exact hs (heq ▸ (by simp [W', hzs] : s ∈ W'))
    exact absurd (hWmax W' hW') (not_le.2 (Finset.card_lt_card hsub))
  have hy₀W' : ∀ s ∈ W, y₀ s = 0 := fun s hs => (hy₀W s).2 hs
  obtain ⟨s₁, hs₁⟩ := hWne
  -- transverse repulsion from the face `{x_W = 0}` (no vertex case: every face is repulsive)
  have hrepW := hrep W ⟨s₁, hs₁⟩
  let lamf : (S → ℝ) → ℝ := fun z => ∑ s ∈ W, z s
  have hlamf_cont : Continuous lamf := continuous_finsetSum _ fun s _ => continuous_apply s
  have hlam_pos : ∀ t, 0 ≤ t → 0 < lamf (x t) := fun t ht =>
    Finset.sum_pos (fun s _ => hpos t ht s) ⟨s₁, hs₁⟩
  have hxy : ∀ t, 0 ≤ t → x t - y₀ ∈ V := fun t ht => by
    have : x t - y₀ = (x t - x 0) - (y₀ - x 0) := by abel
    rw [this]; exact V.sub_mem (hxV t ht) (hΩV y₀ hy₀Ω)
  -- the face part `C` of `Ω` stays a positive distance from the other coordinate hyperplanes
  let C : Set (S → ℝ) := Ω ∩ {z | ∀ s ∈ W, z s = 0}
  have hCclosed : IsClosed {z : S → ℝ | ∀ s ∈ W, z s = 0} := by
    simp only [Set.ofPred_forall]
    exact isClosed_biInter fun s _ => isClosed_eq (continuous_apply s) continuous_const
  have hCc : IsCompact C := hΩc.inter_right hCclosed
  have hCne : C.Nonempty := ⟨y₀, hy₀Ω, hy₀W'⟩
  have hmin : ∀ s, ∃ z ∈ C, IsMinOn (fun z : S → ℝ => z s) C z := fun s =>
    hCc.exists_isMinOn hCne (continuous_apply s).continuousOn
  choose zmin hzminC hzmin using hmin
  obtain ⟨m₀, hm₀, hm₀le⟩ := exists_pos_le_forall
    (fun s => if s ∈ W then 1 else zmin s s) (fun s => by
      by_cases hs : s ∈ W
      · simp [hs]
      · simp only [hs, ite_false]
        exact hmaxC _ (hzminC s).1 (hzminC s).2 s hs)
  let m : ℝ := min (m₀ / 2) M
  have hm : 0 < m := lt_min (half_pos hm₀) hM
  have hmC : ∀ z ∈ C, ∀ s ∉ W, m < z s := by
    intro z hz s hs
    have h1 := hm₀le s
    simp only [hs, ite_false] at h1
    have h2 : zmin s s ≤ z s := hzmin s hz
    have : m ≤ m₀ / 2 := min_le_left _ _
    linarith
  obtain ⟨δ, hδ, τ₀, hτ₀, hrepx⟩ := hrepW y₀ hy₀W' m M hm (min_le_right _ _)
  set τ : ℝ := min τ₀ 1 with hτdef
  have hτ : 0 < τ := lt_min hτ₀ one_pos
  -- the transverse mass `lamf ∘ x` shrinks at most by the factor `τ` while in `A`
  let A : Set (S → ℝ) := {z | ∀ s ∉ W, m < z s} ∩ {z | lamf z < δ}
  have hAopen : IsOpen A := by
    exact (isOpen_setOf_forall_notMem_lt W m).inter (isOpen_lt hlamf_cont continuous_const)
  have hxcont : ContinuousOn x (Ici 0) := fun t ht =>
    (hx t ht).continuousAt.continuousWithinAt
  -- exits: the trajectory leaves `A` through `{x_s ≤ m}` with arbitrarily small `lamf`
  have hexit : ∀ T, 0 ≤ T → ∀ ε > 0, ∃ u, T ≤ u ∧ lamf (x u) < ε ∧ ∃ s ∉ W, x u s ≤ m := by
    intro T hT ε hε
    obtain ⟨σ, hσ, hσmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hT)
      (hlamf_cont.comp_continuousOn (hxcont.mono fun u (hu : u ∈ Icc 0 T) => (hu.1 : (0 : ℝ) ≤ u)))
    have hσpos : 0 < lamf (x σ) := hlam_pos σ hσ.1
    let ε'' := min ε (min (lamf (x σ)) δ)
    have hε'' : 0 < ε'' := lt_min hε (lt_min hσpos hδ)
    let ε' := τ * ε''
    have hε' : 0 < ε' := mul_pos hτ hε''
    have hε''σ : ε'' ≤ lamf (x σ) := (min_le_right _ _).trans (min_le_left _ _)
    let U : Set (S → ℝ) := {z | lamf z < ε'} ∩ {z | ∀ s ∉ W, m < z s}
    have hU : U ∈ 𝓝 y₀ := by
      refine ((isOpen_lt hlamf_cont continuous_const).inter
        (isOpen_setOf_forall_notMem_lt W m)).mem_nhds ?_
      · refine ⟨?_, hmC y₀ ⟨hy₀Ω, hy₀W'⟩⟩
        change lamf y₀ < ε'
        simp only [lamf, Finset.sum_eq_zero hy₀W']
        exact hε'
    obtain ⟨t, htT, hxt⟩ : ∃ t, T ≤ t ∧ x t ∈ U := by
      have := ((mapClusterPt_iff_frequently.1 hy₀Ω U hU).and_eventually
        (eventually_ge_atTop T)).exists
      exact this.imp fun t ht => ⟨ht.2, ht.1⟩
    have ht0 : 0 ≤ t := hT.trans htT
    have hxt' : lamf (x t) < τ * ε'' := hxt.1
    let B : Set ℝ := Icc 0 t ∩ {u | x u ∉ A}
    have hBc : IsCompact B := by
      refine isCompact_Icc.of_isClosed_subset ?_ inter_subset_left
      exact (hxcont.mono fun u (hu : u ∈ Icc 0 t) => (hu.1 : (0 : ℝ) ≤ u))
        |>.preimage_isClosed_of_isClosed isClosed_Icc hAopen.isClosed_compl
    have hmono : ∀ a, 0 ≤ a → a ≤ t → (∀ u, a < u → u < t → x u ∈ A) →
        τ * lamf (x a) ≤ lamf (x t) := by
      intro a ha hat hA
      have h := hrepx x a t hat (fun u hu => hx u (ha.trans hu.1))
        (fun u hu => hxy u (ha.trans hu.1)) (fun u hu => hpos u (ha.trans hu.1))
        fun u hu => ⟨fun s hs => ⟨(hA u hu.1 hu.2).1 s hs, (hbdd u (ha.trans hu.1.le) s).2⟩,
          (hA u hu.1 hu.2).2⟩
      have h' : τ * lamf (x a) ≤ τ₀ * lamf (x a) :=
        mul_le_mul_of_nonneg_right (min_le_left _ _) (hlam_pos a ha).le
      exact h'.trans h
    have hBne : B.Nonempty := by
      by_contra hB
      have hall : ∀ u, 0 < u → u < t → x u ∈ A := fun u hu0 hut => by
        by_contra hu
        exact hB ⟨u, ⟨hu0.le, hut.le⟩, hu⟩
      have h1 := hmono 0 le_rfl ht0 hall
      have h2 : lamf (x σ) ≤ lamf (x 0) := hσmin (show (0 : ℝ) ∈ Icc 0 T from ⟨le_rfl, hT⟩)
      have h4 : τ * ε'' ≤ τ * lamf (x σ) := mul_le_mul_of_nonneg_left hε''σ hτ.le
      have h5 : τ * lamf (x σ) ≤ τ * lamf (x 0) := mul_le_mul_of_nonneg_left h2 hτ.le
      linarith
    obtain ⟨u, hu, humax⟩ := hBc.exists_isMaxOn hBne continuousOn_id
    have hu0 : 0 ≤ u := hu.1.1
    have hlu : τ * lamf (x u) ≤ lamf (x t) := hmono u hu0 hu.1.2 fun w huw hwt => by
      by_contra hw
      have hwu : w ≤ u := humax ⟨⟨hu0.trans huw.le, hwt.le⟩, hw⟩
      exact absurd hwu (not_le.2 huw)
    have hlu' : lamf (x u) < ε'' := lt_of_mul_lt_mul_left (hlu.trans_lt hxt') hτ.le
    refine ⟨u, ?_, hlu'.trans_le (min_le_left _ _), ?_⟩
    · by_contra huT
      have h1 : lamf (x σ) ≤ lamf (x u) := hσmin ⟨hu0, (not_le.1 huT).le⟩
      linarith
    · by_contra hall
      push Not at hall
      exact hu.2 ⟨hall, hlu'.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
  -- compactness: an ω-limit point in `C` with a coordinate `≤ m`
  let F : ℝ → Set (S → ℝ) := fun ε => {z | lamf z ≤ ε} ∩ {z | ∃ s ∉ W, z s ≤ m}
  have hFclosed : ∀ ε, IsClosed (F ε) := fun ε => by
    refine IsClosed.inter (isClosed_le hlamf_cont continuous_const) ?_
    have : {z : S → ℝ | ∃ s ∉ W, z s ≤ m} = ⋃ s ∈ (Wᶜ : Finset S), {z | z s ≤ m} := by
      ext z; simp
    rw [this]
    exact isClosed_biUnion_finset fun s _ => isClosed_le (continuous_apply s) continuous_const
  have hclF : ∀ ε > 0, ∃ z ∈ F ε, z ∈ Ω := fun ε hε => by
    obtain ⟨z, hzF, hz⟩ := exists_mapClusterPt_mem hK (hFclosed ε) hxK
      (Filter.frequently_atTop.2 fun a => by
        obtain ⟨u, hu, hlu, hsu⟩ := hexit (max a 0) (le_max_right _ _) ε hε
        exact ⟨u, (le_max_left _ _).trans hu, hlu.le, hsu⟩)
    exact ⟨z, hzF, hz⟩
  let K' : Set (S → ℝ) := Ω ∩ {z | ∃ s ∉ W, z s ≤ m}
  have hK'c : IsCompact K' := hΩc.inter_right (by
    have : {z : S → ℝ | ∃ s ∉ W, z s ≤ m} = ⋃ s ∈ (Wᶜ : Finset S), {z | z s ≤ m} := by
      ext z; simp
    rw [this]
    exact isClosed_biUnion_finset fun s _ => isClosed_le (continuous_apply s) continuous_const)
  obtain ⟨z₁, hz₁F, hz₁Ω⟩ := hclF 1 one_pos
  obtain ⟨z₂, hz₂, hz₂min⟩ := hK'c.exists_isMinOn ⟨z₁, hz₁Ω, hz₁F.2⟩ hlamf_cont.continuousOn
  have hlam_K' : ∀ z ∈ K', 0 < lamf z := by
    intro z hz
    by_contra hle
    have hzW : ∀ s ∈ W, z s = 0 := by
      have hsum0 : lamf z = 0 :=
        le_antisymm (not_lt.1 hle) (Finset.sum_nonneg fun s _ => hΩnn z hz.1 s)
      exact (Finset.sum_eq_zero_iff_of_nonneg fun s _ => hΩnn z hz.1 s).1 hsum0
    obtain ⟨s, hs, hsm⟩ := hz.2
    exact absurd hsm (not_le.2 (hmC z ⟨hz.1, hzW⟩ s hs))
  have hε₀ := hlam_K' z₂ hz₂
  obtain ⟨z₃, hz₃F, hz₃Ω⟩ := hclF (lamf z₂ / 2) (half_pos hε₀)
  have h1 : lamf z₂ ≤ lamf z₃ := hz₂min ⟨hz₃Ω, hz₃F.2⟩
  have h2 : lamf z₃ ≤ lamf z₂ / 2 := hz₃F.1
  linarith

/-- **Persistence from the absence of boundary ω-limit points, without complex balance.** A
forward trajectory of a mass-action system with positive rate constants, starting in the positive
orthant and bounded above by `M` on `[0, ∞)`, all of whose cluster points are positive, stays
uniformly away from the boundary of the orthant. -/
theorem persistent_of_forall_clusterPt_pos_of_bounded (N : ReactionNetwork S ρ)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {M : ℝ} (hle : ∀ t, 0 ≤ t → ∀ s, x t s ≤ M)
    (hnb : ∀ y, MapClusterPt y atTop x → ∀ s, 0 < y s) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s := by
  classical
  have hpos := Domains.Biology.Dynamics.AndersonSingleLinkageGAC.pos_of_pos_zero N
    (fun r => (hk r).le) hx hx0
  have hbdd : ∀ t, 0 ≤ t → ∀ s, 0 < x t s ∧ x t s ≤ M := fun t ht s =>
    ⟨hpos t ht s, hle t ht s⟩
  let K : Set (S → ℝ) := Icc 0 (fun _ => M)
  have hxK : ∀ t, 0 ≤ t → x t ∈ K := fun t ht =>
    ⟨fun s => (hpos t ht s).le, fun s => (hbdd t ht s).2⟩
  let Ω : Set (S → ℝ) := {z | MapClusterPt z atTop x}
  have hΩc : IsCompact Ω := isCompact_Icc.of_isClosed_subset isClosed_setOfPred_clusterPt
    fun z hz => mem_of_mapClusterPt isClosed_Icc hxK hz
  have hΩpos : ∀ z ∈ Ω, ∀ s, 0 < z s := fun z hz => hnb z hz
  -- a uniform positive lower bound on `Ω`
  obtain ⟨δ₁, hδ₁, hδ₁Ω⟩ : ∃ δ₁ > 0, ∀ z ∈ Ω, ∀ s, δ₁ < z s := by
    rcases Ω.eq_empty_or_nonempty with hΩ | hΩ
    · exact ⟨1, one_pos, fun z hz => by simp [hΩ] at hz⟩
    have hmin : ∀ s, ∃ z ∈ Ω, IsMinOn (fun z : S → ℝ => z s) Ω z := fun s =>
      hΩc.exists_isMinOn hΩ (continuous_apply s).continuousOn
    choose zmin hzminΩ hzmin using hmin
    obtain ⟨ε, hε, hεle⟩ := exists_pos_le_forall (fun s => zmin s s)
      fun s => hΩpos _ (hzminΩ s) s
    refine ⟨ε / 2, half_pos hε, fun z hz s => ?_⟩
    have h1 : zmin s s ≤ z s := hzmin s hz
    linarith [hεle s]
  -- eventually the trajectory stays above `δ₁`
  obtain ⟨T, hT⟩ : ∃ T, ∀ t, T ≤ t → ∀ s, δ₁ < x t s := by
    by_contra hcon
    push Not at hcon
    have hF : IsClosed {z : S → ℝ | ∃ s, z s ≤ δ₁} := by
      have : {z : S → ℝ | ∃ s, z s ≤ δ₁} = ⋃ s, {z | z s ≤ δ₁} := by ext z; simp
      rw [this]
      exact isClosed_iUnion_of_finite fun s => isClosed_le (continuous_apply s) continuous_const
    obtain ⟨z, hzF, hz⟩ := exists_mapClusterPt_mem isCompact_Icc hF hxK
      (Filter.frequently_atTop.2 fun a => hcon a)
    obtain ⟨s, hs⟩ := hzF
    exact absurd hs (not_le.2 (hδ₁Ω z hz s))
  -- on the compact interval `[0, max T 0]` the trajectory is positive
  have hxcont : ∀ s, ContinuousOn (fun t => x t s) (Icc 0 (max T 0)) := fun s t ht =>
    (hasDerivAt_pi.mp (hx t ht.1) s).continuousAt.continuousWithinAt
  have hmin : ∀ s, ∃ τ ∈ Icc 0 (max T 0), IsMinOn (fun t => x t s) (Icc 0 (max T 0)) τ :=
    fun s => isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (le_max_right _ _)) (hxcont s)
  choose τ hτ hτmin using hmin
  obtain ⟨δ₂, hδ₂, hδ₂le⟩ := exists_pos_le_forall (fun s => x (τ s) s)
    fun s => hpos _ (hτ s).1 s
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun t ht s => ?_⟩
  by_cases htT : T ≤ t
  · exact (min_le_left _ _).trans (hT t htT s).le
  · have h1 : x (τ s) s ≤ x t s := hτmin s ⟨ht, (not_le.1 htT).le.trans (le_max_left _ _)⟩
    exact (min_le_right _ _).trans ((hδ₂le s).trans h1)

/-- **Persistence in stoichiometric dimension `≤ 2`, without complex balance** (Pantea 2012,
consequence of Theorem 5.1). For a weakly reversible network with positive rate constants whose
stoichiometric subspace has dimension at most two, every forward trajectory starting in the
positive orthant and bounded above on `[0, ∞)` stays uniformly away from the boundary of the
orthant. -/
theorem persistent_of_finrank_le_two_of_bounded (N : ReactionNetwork S ρ)
    (hdim : Module.finrank ℝ N.stoichiometricSubspace ≤ 2) (hwr : N.IsWeaklyReversible)
    {k : ρ → ℝ} (hk : ∀ r, 0 < k r)
    {x : ℝ → S → ℝ} (hx : ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hx0 : ∀ s, 0 < x 0 s) {M : ℝ} (hle : ∀ t, 0 ≤ t → ∀ s, x t s ≤ M) :
    ∃ δ > 0, ∀ t, 0 ≤ t → ∀ s, δ ≤ x t s := by
  have hM : 0 < max M 1 := lt_max_of_lt_right one_pos
  have hle' : ∀ t, 0 ≤ t → ∀ s, x t s ≤ max M 1 := fun t ht s =>
    (hle t ht s).trans (le_max_left _ _)
  exact persistent_of_forall_clusterPt_pos_of_bounded N hk hx hx0 hle'
    fun _ hy => no_boundary_clusterPt_of_forall_transverseRepulsive N hk
      (fun _ hW => transverseRepulsive_of_finrank_le_two N hdim hwr hk hW) hx hx0 hM hle' hy

/-- **The Wanted statement** `persistent_of_finrank_two` of
`WantedExt.Biology.Biophysics.LowDimensionalPersistenceWanted`, in its own form (dimension exactly
two, `|x t s| ≤ C`, `IsPositiveTrajectory` unfolded, eventual lower bounds). -/
theorem persistent_of_finrank_two (N : ReactionNetwork S ρ)
    (hwr : N.IsWeaklyReversible) (hdim : Module.finrank ℝ N.stoichiometricSubspace = 2)
    (k : ρ → ℝ) (hk : ∀ r, 0 < k r) (x : ℝ → S → ℝ)
    (hx : (∀ s, 0 < x 0 s) ∧ ∀ t, 0 ≤ t → HasDerivAt x (N.massActionField k (x t)) t)
    (hbdd : ∃ C, ∀ t, 0 ≤ t → ∀ s, |x t s| ≤ C) :
    ∀ s, ∃ δ > 0, ∀ᶠ t in atTop, δ ≤ x t s := by
  obtain ⟨C, hC⟩ := hbdd
  obtain ⟨δ, hδ, hlow⟩ := persistent_of_finrank_le_two_of_bounded N hdim.le hwr hk hx.2 hx.1
    (M := C) fun t ht s => (le_abs_self _).trans (hC t ht s)
  intro s
  exact ⟨δ, hδ, (eventually_ge_atTop 0).mono fun t ht => hlow t ht s⟩

end Domains.Biology.Dynamics.LowDimMultiLinkageGAC
