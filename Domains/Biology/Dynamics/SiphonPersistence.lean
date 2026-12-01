/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.SiphonPrimeDecomposition
public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# The siphon criterion for persistence of reaction networks

For a finite species set and a finite reaction set, consider real-analytic rates that depend
only on their reactants, are nondecreasing in each reactant concentration in the nonnegative
orthant, and vanish there exactly when some reactant is absent. If the network is conservative
and each siphon contains the support of a P-semiflow, every omega-limit point of every global
nonnegative solution starting in the positive orthant has positive coordinates.

A positive conserved vector bounds the trajectory and thus its speed. At a limit point, a
zero coordinate cannot have a positive derivative: a sufficiently late visit near the point
would then require growth in that coordinate over a fixed preceding interval. The zero set
would therefore be a siphon, contradicting its supported P-semiflow's positive conserved mass.
The proof does not need an invariant omega-limit set or an analytic flow. Global nonnegative
solutions are explicit, as in the source's definition of the omega-limit set. An empty species
set is also allowed, in which case the coordinatewise conclusion is vacuous.

## References

* David Angeli, Patrick De Leenheer, and Eduardo D. Sontag,
  *A Petri net approach to the study of persistence in chemical reaction networks*, Mathematical
  Biosciences 210 (2007), 598–618, Theorem 2 and Proposition 5.4.
-/

@[expose] public section

namespace WantedExt.Biology.Biophysics.SiphonPersistenceWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced Filter Topology

variable {S ρ : Type*} (N : ReactionNetwork S ρ)

/-- The stoichiometry matrix entry `Γ_{jr} = β_{rj} - α_{rj}`, where `α_{rj} = src r j` and
`β_{rj} = prod r j` are the coefficients of the species `j` in the reactant and product complexes
of the reaction `r` of `N`. -/
def stoich (j : S) (r : ρ) : ℝ :=
  (N.prod r j : ℝ) - N.src r j

/-- Admissible reaction rates `R : ℝ^S → ℝ^ρ` in the sense of the source: each `R_r` is real
analytic on an open set containing the closed nonnegative orthant `𝒪₊ = Set.Ici 0`, depends only
on the reactants of `r`, is nondecreasing
in each reactant concentration on `𝒪₊`, vanishes on `𝒪₊` when a reactant concentration is zero
and is positive on `𝒪₊` when all reactant concentrations are positive. -/
structure IsAdmissibleRate [Fintype S] [DecidableEq S] (R : (S → ℝ) → ρ → ℝ) : Prop where
  analytic : ∃ U : Set (S → ℝ), IsOpen U ∧ Set.Ici 0 ⊆ U ∧
    ∀ r, AnalyticOnNhd ℝ (fun x => R x r) U
  reactants : ∀ r x y, (∀ j, 0 < N.src r j → x j = y j) → R x r = R y r
  monotone : ∀ r, ∀ x ∈ Set.Ici (0 : S → ℝ), ∀ j, 0 < N.src r j →
    0 ≤ fderiv ℝ (fun z => R z r) x (Pi.single j 1)
  zero_of_reactant_zero : ∀ r, ∀ x ∈ Set.Ici (0 : S → ℝ), (∃ j, 0 < N.src r j ∧ x j = 0) →
    R x r = 0
  pos_of_reactants_pos : ∀ r, ∀ x ∈ Set.Ici (0 : S → ℝ), (∀ j, 0 < N.src r j → 0 < x j) →
    0 < R x r

/-- For finitely many reactions (`[Fintype ρ]`), the vector field `S ↦ Γ R(S)`, whose `j`-th
coordinate is `∑_{r : ρ} Γ_{jr} R_r(S)`. -/
noncomputable def field [Fintype ρ] (R : (S → ℝ) → ρ → ℝ) (x : S → ℝ) : S → ℝ :=
  fun j => ∑ r, stoich N j r * R x r

/-- For finitely many reactions (`[Fintype ρ]`), `φ` is a solution of `Ṡ = Γ R(S)` on `[0, ∞)`
in `𝒪₊` starting at `x₀`. -/
def IsSolution [Fintype ρ] (R : (S → ℝ) → ρ → ℝ) (x₀ : S → ℝ) (φ : ℝ → S → ℝ) : Prop :=
  φ 0 = x₀ ∧ ∀ t, 0 ≤ t → φ t ∈ Set.Ici 0 ∧
    HasDerivWithinAt φ (field N R (φ t)) (Set.Ici 0) t

/-- The network with rates `R` is persistent: for every initial state with all concentrations
positive, every `ω`-limit point of its solution (a limit of `φ t_n` along some `t_n → ∞`) has all
concentrations positive, that is, lies off the boundary of `𝒪₊`. -/
def IsPersistent [Fintype ρ] (R : (S → ℝ) → ρ → ℝ) : Prop :=
  ∀ x₀ : S → ℝ, (∀ j, 0 < x₀ j) → ∀ φ, IsSolution N R x₀ φ →
    ∀ y, MapClusterPt y atTop φ → ∀ j, 0 < y j

/-- For finitely many species (`[Fintype S]`), a P-semiflow: a nonzero nonnegative vector `c`
with `c Γ = 0`, that is, `∑_{j : S} c_j Γ_{jr} = 0` for every reaction `r`. -/
def IsPSemiflow [Fintype S] (c : S → ℝ) : Prop :=
  (∀ j, 0 ≤ c j) ∧ c ≠ 0 ∧ ∀ r, ∑ j, c j * stoich N j r = 0

/-- For finitely many species (`[Fintype S]`), the associated Petri net is conservative: there
is a vector `c` with all entries positive and `c Γ = 0`, that is, `∑ j, c j * stoich N j r = 0`
for every reaction `r`. -/
def IsConservative [Fintype S] : Prop :=
  ∃ c : S → ℝ, (∀ j, 0 < c j) ∧ ∀ r, ∑ j, c j * stoich N j r = 0

/- **Coordinate formula for the reaction field.** Each coordinate is the sum of the rates
weighted by the corresponding stoichiometric displacements. -/
theorem field_apply [Fintype ρ] (R : (S → ℝ) → ρ → ℝ) (x : S → ℝ) (j : S) :
    field N R x j = ∑ r, stoich N j r * R x r := rfl

/- **Trajectory characterization.** A solution starts at `x₀`, is nonnegative, and satisfies
the reaction equation on the nonnegative time ray. -/
theorem isSolution_iff [Fintype ρ] (R : (S → ℝ) → ρ → ℝ) (x₀ : S → ℝ) (φ : ℝ → S → ℝ) :
    IsSolution N R x₀ φ ↔ φ 0 = x₀ ∧ ∀ t, 0 ≤ t → φ t ∈ Set.Ici 0 ∧
      HasDerivWithinAt φ (field N R (φ t)) (Set.Ici 0) t := Iff.rfl

/- **Persistence characterization.** A network with rates `R` is persistent if and only if
every infinite-time cluster point of every global nonnegative solution starting at a strictly
positive state is strictly positive in every coordinate. -/
theorem isPersistent_iff [Fintype ρ] (R : (S → ℝ) → ρ → ℝ) :
    IsPersistent N R ↔ ∀ x₀ : S → ℝ, (∀ j, 0 < x₀ j) → ∀ φ, IsSolution N R x₀ φ →
      ∀ y, MapClusterPt y atTop φ → ∀ j, 0 < y j := Iff.rfl

/- **P-semiflow characterization.** A P-semiflow is a nonnegative nonzero vector in the
left kernel of the stoichiometry matrix. -/
theorem isPSemiflow_iff [Fintype S] (c : S → ℝ) :
    IsPSemiflow N c ↔ (∀ j, 0 ≤ c j) ∧ c ≠ 0 ∧ ∀ r, ∑ j, c j * stoich N j r = 0 := Iff.rfl

/-- **Conservativity from a positive P-semiflow.** A semiflow with positive entries at all
species witnesses conservativity. -/
theorem IsPSemiflow.isConservative [Fintype S] {c : S → ℝ} (hc : IsPSemiflow N c)
    (hpos : ∀ j, 0 < c j) : IsConservative N := ⟨c, hpos, hc.2.2⟩

open Set

private theorem continuousAt_field [Fintype S] [DecidableEq S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsAdmissibleRate N R) {x : S → ℝ} (hx : x ∈ Ici 0) :
    ContinuousAt (field N R) x := by
  obtain ⟨U, _, hU, hA⟩ := hR.analytic
  have hr (r : ρ) : ContinuousAt (fun z => R z r) x := (hA r x (hU hx)).continuousAt
  apply continuousAt_pi.2
  intro j
  simp only [field]
  fun_prop

private theorem weighted_sum_eq [Fintype S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} {x₀ : S → ℝ} {φ : ℝ → S → ℝ} (hφ : IsSolution N R x₀ φ)
    {c : S → ℝ} (hc : ∀ r, ∑ j, c j * stoich N j r = 0) {t : ℝ} (ht : 0 ≤ t) :
    ∑ j, c j * φ t j = ∑ j, c j * x₀ j := by
  have hzero (x : S → ℝ) : ∑ j, c j * field N R x j = 0 := by
    calc
      ∑ j, c j * field N R x j = ∑ j, ∑ r, (c j * stoich N j r) * R x r := by
        simp only [field, Finset.mul_sum, mul_assoc]
      _ = ∑ r, ∑ j, (c j * stoich N j r) * R x r := Finset.sum_comm
      _ = 0 := by simp [← Finset.sum_mul, hc]
  have hder (u : ℝ) (hu : 0 ≤ u) :
      HasDerivWithinAt (fun v => ∑ j, c j * φ v j) 0 (Ici 0) u := by
    exact (HasDerivWithinAt.fun_sum fun j _ =>
      ((hasDerivWithinAt_pi.mp (hφ.2 u hu).2) j).const_mul (c j)).congr_deriv (hzero (φ u))
  have hcont : ContinuousOn (fun u => ∑ j, c j * φ u j) (Ici 0) :=
    fun u hu => (hder u hu).continuousWithinAt
  rw [← hφ.1]
  exact constant_of_has_deriv_right_zero (hcont.mono Icc_subset_Ici_self)
    (fun u hu => (hder u hu.1).mono (Ici_subset_Ici.mpr hu.1)) t ⟨ht, le_rfl⟩

private theorem field_nonpos_of_cluster [Fintype S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} {x₀ y : S → ℝ} {φ : ℝ → S → ℝ} (hφ : IsSolution N R x₀ φ)
    (hy : MapClusterPt y atTop φ) {j : S} (hj : y j = 0)
    (hcont : ContinuousAt (field N R) y) {M : ℝ} (hM : 0 < M)
    (hspeed : ∀ t, 0 ≤ t → ‖field N R (φ t)‖ ≤ M) : field N R y j ≤ 0 := by
  by_contra! hp
  let a := field N R y j / 2
  have ha : 0 < a := by dsimp [a]; positivity
  have hlocal : {z | a < field N R z j} ∈ 𝓝 y :=
    continuousAt_const.eventually_lt ((continuous_apply j).continuousAt.comp hcont)
      (by dsimp [a]; linarith)
  obtain ⟨ε, hε, hnear⟩ := Metric.mem_nhds_iff.mp hlocal
  let δ := (ε / 2) / M
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδM : M * δ = ε / 2 := by
    dsimp [δ]
    rw [mul_comm, div_mul_cancel₀ _ hM.ne']
  have hsmall : ∀ᶠ z in 𝓝 y, z j < a * δ :=
    (continuous_apply j).continuousAt.eventually_lt continuousAt_const
      (by rw [hj]; exact mul_pos ha hδ)
  have hclose : ∀ᶠ z in 𝓝 y, z ∈ Metric.ball y (ε / 2) ∧ z j < a * δ :=
    Filter.Eventually.and (Metric.ball_mem_nhds y (half_pos hε)) hsmall
  obtain ⟨t, ⟨hty, htj⟩, ht⟩ :=
    ((hy.frequently hclose).and_eventually (eventually_ge_atTop δ)).exists
  have hbounded (s : ℝ) (hs : s ∈ Icc (t - δ) t) : dist (φ s) y < ε := by
    have hs₀ : 0 ≤ s := by linarith [hs.1]
    have ht₀ : 0 ≤ t := hδ.le.trans ht
    have hst : dist (φ s) (φ t) ≤ M * (t - s) := by
      rw [dist_comm, dist_eq_norm]
      have h := (convex_Ici (0 : ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun u hu => (hφ.2 u hu).2) hspeed hs₀ ht₀
      simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hs.2)] using h
    calc
      dist (φ s) y ≤ dist (φ s) (φ t) + dist (φ t) y := dist_triangle _ _ _
      _ < M * δ + ε / 2 := add_lt_add_of_le_of_lt
        (hst.trans (mul_le_mul_of_nonneg_left (by linarith [hs.1]) hM.le)) hty
      _ = ε := by rw [hδM]; ring
  have hder (s : ℝ) (hs : 0 ≤ s) := (hasDerivWithinAt_pi.mp (hφ.2 s hs).2) j
  have hcontRay : ContinuousOn (fun u => φ u j) (Ici 0) :=
    fun u hu => (hder u hu).continuousWithinAt
  have hleft : 0 ≤ t - δ := sub_nonneg.mpr ht
  obtain ⟨s, hs, hSlope⟩ := exists_hasDerivAt_eq_slope (fun u => φ u j)
    (fun u => field N R (φ u) j) (a := t - δ) (b := t) (by linarith)
    (hcontRay.mono (Icc_subset_Ici_self.trans (Ici_subset_Ici.mpr hleft)))
    (fun u hu => (hder u (hleft.trans hu.1.le)).hasDerivAt (Ici_mem_nhds (hleft.trans_lt hu.1)))
  have hlarge : a < field N R (φ s) j := hnear (hbounded s ⟨hs.1.le, hs.2.le⟩)
  have hinc : a * δ < φ t j - φ (t - δ) j := by
    rw [hSlope, sub_sub_cancel] at hlarge
    exact (lt_div_iff₀ hδ).mp hlarge
  have hstart : 0 ≤ φ (t - δ) j := (hφ.2 (t - δ) (sub_nonneg.mpr ht)).1 j
  linarith

/-- **Siphon criterion for persistence** (Angeli–De Leenheer–Sontag 2007, Theorem 2). For
admissible rates `R`, if the associated Petri net is conservative and each siphon contains the
support of a P-semiflow, then the network is persistent.

Source: D. Angeli, P. De Leenheer, E. D. Sontag, Math. Biosci. 210 (2007) 598–618,
Theorem 2. -/
theorem isPersistent_of_siphon [Fintype S] [DecidableEq S] [Fintype ρ]
    {R : (S → ℝ) → ρ → ℝ} (hR : IsAdmissibleRate N R) (hcons : IsConservative N)
    (hsiph : ∀ Z : Finset S, SiphonPrimeDecompositionWanted.IsSiphon N Z →
      ∃ c : S → ℝ, IsPSemiflow N c ∧ ∀ j, 0 < c j → j ∈ Z) :
    IsPersistent N R := by
  intro x₀ hx₀ φ hφ y hy j
  by_contra! hj
  have hlate : ∀ᶠ t : ℝ in atTop, 0 ≤ t := eventually_ge_atTop 0
  have hy₀ : y ∈ Ici (0 : S → ℝ) :=
    isClosed_Ici.mem_of_mapClusterPt hy (hlate.mono fun t ht => (hφ.2 t ht).1)
  have hjzero : y j = 0 := le_antisymm hj (hy₀ j)
  obtain ⟨w, hw, hwΓ⟩ := hcons
  let b (i : S) := (∑ k, w k * x₀ k) / w i
  have hbox (t : ℝ) (ht : 0 ≤ t) : φ t ∈ Icc (0 : S → ℝ) b := by
    refine ⟨(hφ.2 t ht).1, fun i => (le_div_iff₀ (hw i)).mpr ?_⟩
    rw [mul_comm, ← weighted_sum_eq N hφ hwΓ ht]
    exact Finset.single_le_sum (fun k _ => mul_nonneg (hw k).le ((hφ.2 t ht).1 k))
      (Finset.mem_univ i)
  have hfbox : ContinuousOn (field N R) (Icc (0 : S → ℝ) b) := fun x hx =>
    (continuousAt_field N hR hx.1).continuousWithinAt
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hfbox
  have hfield (i : S) (hi : y i = 0) : field N R y i ≤ 0 :=
    field_nonpos_of_cluster N hφ hy hi (continuousAt_field N hR hy₀)
      (lt_of_lt_of_le zero_lt_one (le_max_right M 1))
      (fun t ht => (hM (φ t) (hbox t ht)).trans (le_max_left M 1))
  let Z := Finset.univ.filter fun i => y i = 0
  have hmem (i : S) : i ∈ Z ↔ y i = 0 := by simp [Z]
  have hz : SiphonPrimeDecompositionWanted.IsSiphon N Z := by
    apply SiphonPrimeDecompositionWanted.isSiphon_iff_reaction_closed.mpr
    refine ⟨⟨j, (hmem j).mpr hjzero⟩, ?_⟩
    rintro r ⟨i, hi, hr⟩
    by_contra! hnone
    have hrate : 0 < R y r := hR.pos_of_reactants_pos r y hy₀ fun k hk =>
      lt_of_le_of_ne (hy₀ k) fun h => (not_lt_of_ge (hnone k ((hmem k).mpr h.symm))) hk
    have hterm (q : ρ) : 0 ≤ stoich N i q * R y q := by
      by_cases hreact : 0 < N.src q i
      · rw [hR.zero_of_reactant_zero q y hy₀ ⟨i, hreact, (hmem i).mp hi⟩, mul_zero]
      · have hs : N.src q i = 0 := Nat.eq_zero_of_not_pos hreact
        have hnonneg : 0 ≤ R y q := by
          by_cases he : ∃ k, 0 < N.src q k ∧ y k = 0
          · exact (hR.zero_of_reactant_zero q y hy₀ he).ge
          · exact (hR.pos_of_reactants_pos q y hy₀ fun k hk =>
              lt_of_le_of_ne (hy₀ k) fun h => he ⟨k, hk, h.symm⟩).le
        simpa [stoich, hs] using mul_nonneg (Nat.cast_nonneg (N.prod q i)) hnonneg
    have hs : N.src r i = 0 := Nat.eq_zero_of_le_zero (hnone i hi)
    have hpos : 0 < stoich N i r * R y r := by
      simpa [stoich, hs] using mul_pos (Nat.cast_pos.mpr hr) hrate
    have hle := Finset.single_le_sum (fun q (_ : q ∈ Finset.univ) => hterm q) (Finset.mem_univ r)
    exact (not_lt_of_ge (hfield i ((hmem i).mp hi))) (hpos.trans_le hle)
  obtain ⟨c, ⟨hc₀, hcne, hcΓ⟩, hsupport⟩ := hsiph Z hz
  have hmass : 0 < ∑ i, c i * x₀ i := by
    have ⟨i, hi⟩ : ∃ i, c i ≠ 0 := by
      by_contra! hall
      exact hcne (funext hall)
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hc₀ i) (hx₀ i).le)
      ⟨i, Finset.mem_univ i, mul_pos (lt_of_le_of_ne (hc₀ i) hi.symm) (hx₀ i)⟩
  have hclosed : IsClosed {x : S → ℝ | ∑ i, c i * x i = ∑ i, c i * x₀ i} := by
    apply isClosed_eq _ continuous_const
    fun_prop
  have hlimit := hclosed.mem_of_mapClusterPt hy
    (hlate.mono fun t ht => weighted_sum_eq N hφ hcΓ ht)
  have hvanish : ∑ i, c i * y i = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : 0 < c i
    · rw [(hmem i).mp (hsupport i hi), mul_zero]
    · rw [le_antisymm (le_of_not_gt hi) (hc₀ i), zero_mul]
  exact hmass.ne' (hlimit.symm.trans hvanish)

end WantedExt.Biology.Biophysics.SiphonPersistenceWanted
