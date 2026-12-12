/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.ODE.Basic
public import Mathlib.Basic.NNReal.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.ODE.GatedOrthantInvariance
import MathlibExt.Analysis.ODE.RectangularInvariant

/-!
# Multitype birth–death no-sample and tree-edge ODEs

Time is **age before the present**, `u = T - t`, so `d/du` is the paper's `-d/dt`.
On each constant-rate epoch, the no-sample field is a polynomial in the state `p`;
its directional derivative in `g` is the tree-edge field. The unit box is invariant for
solutions `p`, whereas nonnegativity, not a unit upper bound, is preserved for `g`.

These are results about the deterministic ODEs. Evaluating the marked generator gives
the right-hand side of equation (2). This does not construct a law on branching paths or
prove that the probability of leaving no sampled descendants solves that equation.

Sources: D. Kühnert, T. Stadler, T. G. Vaughan and A. J. Drummond,
“Phylodynamics with Migration: A Computational Framework to Quantify Population Structure
from Genomic Data”, Molecular Biology and Evolution 33 (2016), 2102–2116,
https://doi.org/10.1093/molbev/msw064, “New Approaches”, equations (1) and (2).
-/

@[expose] public section

noncomputable section

open Set
open scoped NNReal

namespace Domains.Biology.Phylogenetics.MultitypeBirthDeath

/-- The rates on one constant-rate interval. A type `i` lineage can add a lineage of type `j`
(including `i`), die, be sampled, or change to type `j`. All rates are nonnegative;
the migration matrix has zero diagonal.

Sources: Kühnert et al. (2016), “The Multitype Birth–Death Process”, doi:10.1093/molbev/msw064. -/
structure Rates (ι : Type*) where
  birth : ι → ι → ℝ≥0
  death : ι → ℝ≥0
  sampling : ι → ℝ≥0
  migration : ι → ι → ℝ≥0
  migration_self : ∀ i, migration i i = 0

/-- Piecewise-constant multitype birth–death parameters for one founder of the specified type.
The `n` epochs are indexed from the present backward, with strictly increasing ages beginning
at zero; the last endpoint is the age of the origin. Birth, death and serial sampling rates
may differ across epochs, but migration is the same in every epoch. Removal after a serial
sample has probability `removal`; present sampling of type `i` has probability `present i`.
Both probabilities lie in `[0,1]`.

Sources: Kühnert et al. (2016), “The Multitype Birth–Death Process”, doi:10.1093/molbev/msw064. -/
structure Skyline (ι : Type*) (n : ℕ) where
  founder : ι
  age : Fin (n + 1) → ℝ
  age_zero : age 0 = 0
  age_strictMono : StrictMono age
  rates : Fin n → Rates ι
  migration_fixed : ∀ k l, (rates k).migration = (rates l).migration
  removal : Icc (0 : ℝ) 1
  present : ι → Icc (0 : ℝ) 1

variable {ι : Type*} {n : ℕ}

/-- For a finite type space, the total per-lineage event intensity at `i` is the sum of
birth and migration rates to all types, plus the death and serial sampling rates at `i`.

Sources: Kühnert et al. (2016), equations (1)–(2), doi:10.1093/molbev/msw064. -/
def Rates.totalRate [Fintype ι] (R : Rates ι) (i : ι) : ℝ :=
  (∑ j, ((R.birth i j : ℝ) + R.migration i j)) + R.death i + R.sampling i

/-- The marked jump generator for one lineage of type `i` in a finite type space, with
removal probability `r ∈ [0,1]`. The payoff `v` takes a sampling mark and the list of
resulting lineages (parent first at a birth). A death gives the empty list, migration a
singleton, and a marked sample removes the lineage with probability `r`. Each event rate
multiplies the change from the current unmarked singleton payoff.

Sources: Kühnert et al. (2016), “The Multitype Birth–Death Process”, doi:10.1093/molbev/msw064. -/
def Rates.lineageGenerator [Fintype ι] (R : Rates ι) (r : Icc (0 : ℝ) 1)
    (v : Bool → List ι → ℝ) (i : ι) : ℝ :=
  -(R.totalRate i) * v false [i] + (∑ j, (R.birth i j : ℝ) * v false [i, j]) +
    (∑ j, (R.migration i j : ℝ) * v false [j]) + (R.death i : ℝ) * v false [] +
    (R.sampling i : ℝ) * ((r : ℝ) * v true [] + (1 - r) * v true [i])

/-- For a finite type space with decidable equality, the marked population generator sums the
per-lineage generator over the current multiset with multiplicity. A jump replaces precisely
the selected occurrence by its resulting lineages and reports whether the jump sampled it.
With one founder `i` the initial population is `{i}`. Removal after sampling has probability `r`.

Sources: Kühnert et al. (2016), “The Multitype Birth–Death Process”, doi:10.1093/molbev/msw064. -/
def Rates.populationGenerator [Fintype ι] [DecidableEq ι] (R : Rates ι) (r : Icc (0 : ℝ) 1)
    (v : Bool → Multiset ι → ℝ) (z : Multiset ι) : ℝ :=
  (z.map fun i => R.lineageGenerator r (fun b xs => v b (z.erase i + (xs : Multiset ι))) i).sum

/-- The empty population is absorbing: for any finite type space with decidable equality,
any rates, removal probability, and marked payoff, its generator vanishes there.

Sources: Kühnert et al. (2016), “The Multitype Birth–Death Process”, doi:10.1093/molbev/msw064. -/
theorem Rates.populationGenerator_empty [Fintype ι] [DecidableEq ι] (R : Rates ι)
    (r : Icc (0 : ℝ) 1) (v : Bool → Multiset ι → ℝ) : R.populationGenerator r v 0 = 0 := by
  simp [Rates.populationGenerator]

/-- At type `i`, the removal intensity is `μᵢ + r ψᵢ`, for nonnegative death and serial
sampling rates and removal probability `r ∈ [0,1]`.

Sources: Kühnert et al. (2016), “Parameterization of the Multitype Birth Death Model”,
doi:10.1093/molbev/msw064. -/
def Rates.removalIntensity (R : Rates ι) (r : Icc (0 : ℝ) 1) (i : ι) : ℝ :=
  (R.death i : ℝ) + (r : ℝ) * R.sampling i

/-- In one epoch with nonnegative rates and removal probability `r ∈ [0,1]`, the type-`i` to
`j` reproduction ratio is `λᵢⱼ/(μᵢ+rψᵢ)` when its denominator is positive, and is undefined
otherwise. The ratio ignores changes of type during the lifetime.

Sources: Kühnert et al. (2016), “Parameterization of the Multitype Birth Death Model”,
doi:10.1093/molbev/msw064. -/
def Rates.reproductionRatio (R : Rates ι) (r : Icc (0 : ℝ) 1) (i j : ι) : Option ℝ :=
  if 0 < R.removalIntensity r i then some ((R.birth i j : ℝ) / R.removalIntensity r i) else none

/-- In one epoch with nonnegative rates, the serial sampling fraction at `i` is
`ψᵢ/(μᵢ+ψᵢ)` when the denominator is positive, and is undefined otherwise.

Sources: Kühnert et al. (2016), “Parameterization of the Multitype Birth Death Model”,
doi:10.1093/molbev/msw064. -/
def Rates.samplingFraction (R : Rates ι) (i : ι) : Option ℝ :=
  if 0 < (R.death i : ℝ) + R.sampling i then
    some ((R.sampling i : ℝ) / ((R.death i : ℝ) + R.sampling i)) else none

/-- The finite-type no-sample backward field evaluated at a real vector `p`:
`Fᵢ(p) = -qᵢ pᵢ + ∑ⱼ λᵢⱼ pᵢ pⱼ + ∑ⱼ mᵢⱼ pⱼ + μᵢ`, with total event rate `qᵢ`.
The quadratic term requires both children at a birth to leave no samples.

Sources: Kühnert et al. (2016), equation (2), doi:10.1093/molbev/msw064. -/
def Rates.noSampleField [Fintype ι] (R : Rates ι) (p : ι → ℝ) (i : ι) : ℝ :=
  -(R.totalRate i) * p i + (∑ j, (R.birth i j : ℝ) * p i * p j) +
    (∑ j, (R.migration i j : ℝ) * p j) + R.death i

/-- On a finite type space, let `p` be any real weight vector and let the removal probability
lie in `[0,1]`. The marked lineage generator on the product of child weights for an unmarked
jump (zero for a marked jump) equals the polynomial on the right-hand side of equation (2).
The removal probability cancels; the sampling rate remains in the total rate. This algebraic
identity uses no time-dependent trajectory or stochastic path law.

Sources: Kühnert et al. (2016), first-step argument for equation (2), doi:10.1093/molbev/msw064. -/
theorem Rates.generator_noSample [Fintype ι] (R : Rates ι) (r : Icc (0 : ℝ) 1)
    (p : ι → ℝ) (i : ι) :
    R.lineageGenerator r (fun sampled xs => if sampled then 0 else (xs.map p).prod) i =
      R.noSampleField p i := by
  simp [Rates.lineageGenerator, Rates.noSampleField, mul_assoc]

/-- For a finite type space and real vectors `p` and `g`, the tip-typed edge field is
`Gᵢ(p,g) = -qᵢ gᵢ + ∑ⱼ mᵢⱼ gⱼ + ∑ⱼ λᵢⱼ pⱼ gᵢ + ∑ⱼ λᵢⱼ pᵢ gⱼ`.
The two birth terms distinguish which child continues the observed edge.

Sources: Kühnert et al. (2016), equation (1), doi:10.1093/molbev/msw064. -/
def Rates.densityField [Fintype ι] (R : Rates ι) (p g : ι → ℝ) (i : ι) : ℝ :=
  -(R.totalRate i) * g i + (∑ j, (R.migration i j : ℝ) * g j) +
    (∑ j, (R.birth i j : ℝ) * p j * g i) + (∑ j, (R.birth i j : ℝ) * p i * g j)

/-- On a finite type space, at every real state `p` and in every real direction `g`,
the directional derivative of the no-sample field is precisely the tip-typed edge field.
Both assignments of the continuing lineage at a birth arise from differentiating the product.

Sources: derived here by comparing Kühnert et al. (2016), equations (1)–(2),
doi:10.1093/molbev/msw064. -/
theorem Rates.hasDerivAt_noSampleField_line [Fintype ι] (R : Rates ι) (p g : ι → ℝ) :
    HasDerivAt (fun h : ℝ => R.noSampleField (fun i => p i + h * g i)) (R.densityField p g) 0 := by
  have hP (j : ι) : HasDerivAt (fun h : ℝ => p j + h * g j) (g j) 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).mul_const (g j)).const_add (p j))
  apply hasDerivAt_pi.mpr
  intro i
  have hB (j : ι) : HasDerivAt
      (fun h : ℝ => (R.birth i j : ℝ) * (p i + h * g i) * (p j + h * g j))
      ((R.birth i j : ℝ) * p j * g i + R.birth i j * p i * g j) 0 := by
    apply (((hP i).const_mul (R.birth i j : ℝ)).mul (hP j)).congr_deriv
    simp only [zero_mul, add_zero]
    ring
  have hD := ((((hP i).const_mul (-(R.totalRate i))).add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => hB j))).add
    (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ => (hP j).const_mul (R.migration i j : ℝ))))
    |>.add_const (R.death i : ℝ)
  apply hD.congr_deriv
  simp only [Rates.densityField, Finset.sum_add_distrib]
  ring

/-- The four possible younger ends of an edge of a tip-typed tree: a serial leaf, a
sampled ancestor with a continuing edge, a present leaf, or a binary split. Samples carry
an observed type; an entering child-edge density is a nonnegative weight for each type.

Sources: Kühnert et al. (2016), initial conditions after equation (1), doi:10.1093/molbev/msw064. -/
inductive EdgeEnd (ι : Type*) where
  | serialLeaf (observed : ι)
  | sampledAncestor (observed : ι) (child : ι → ℝ≥0)
  | presentLeaf (observed : ι)
  | split (left right : ι → ℝ≥0)

/-- For a finite type space with decidable equality, no-sample values `p`, removal probability
`r`, and present sampling probabilities `ρ`, the younger-end density at a recorded sample is
zero off its observed type. On that type it is `ψᵢ(r+(1-r)pᵢ)` at a serial leaf,
`ψᵢ(1-r)g¹ᵢ` at a sampled ancestor and `ρᵢ` at a present leaf. A split sums
`λᵢⱼ(g¹ᵢg²ⱼ+g¹ⱼg²ᵢ)` over both daughter assignments. All probability inputs are in `[0,1]`.

Sources: Kühnert et al. (2016), initial conditions after equation (1), doi:10.1093/molbev/msw064. -/
def EdgeEnd.boundary [Fintype ι] [DecidableEq ι] (e : EdgeEnd ι) (R : Rates ι)
    (r : Icc (0 : ℝ) 1) (ρ p : ι → Icc (0 : ℝ) 1) (i : ι) : ℝ :=
  match e with
  | .serialLeaf j => if i = j then (R.sampling i : ℝ) * (r + (1 - (r : ℝ)) * p i) else 0
  | .sampledAncestor j v => if i = j then (R.sampling i : ℝ) * (1 - (r : ℝ)) * v i else 0
  | .presentLeaf j => if i = j then (ρ i : ℝ) else 0
  | .split v w => ∑ j, (R.birth i j : ℝ) * ((v i : ℝ) * w j + (v j : ℝ) * w i)

/-- Each of the four tip-typed initial densities is nonnegative for nonnegative rates and
child densities and removal, present sampling and no-sample probabilities in `[0,1]`,
on a finite type space with decidable equality. No unit upper bound on a density is asserted.

Sources: derived here from Kühnert et al. (2016), equation (1), doi:10.1093/molbev/msw064. -/
theorem EdgeEnd.boundary_nonneg [Fintype ι] [DecidableEq ι] (e : EdgeEnd ι) (R : Rates ι)
    (r : Icc (0 : ℝ) 1) (ρ p : ι → Icc (0 : ℝ) 1) (i : ι) :
    0 ≤ e.boundary R r ρ p i := by
  have hr := sub_nonneg.mpr r.property.2
  cases e with
  | serialLeaf j =>
    exact ite_nonneg (mul_nonneg (R.sampling i).coe_nonneg
      (add_nonneg r.property.1 (mul_nonneg hr (p i).property.1))) le_rfl
  | sampledAncestor j v =>
    exact ite_nonneg (mul_nonneg (mul_nonneg (R.sampling i).coe_nonneg hr) (v i).coe_nonneg) le_rfl
  | presentLeaf j => exact ite_nonneg (ρ i).property.1 le_rfl
  | split v w =>
    exact Finset.sum_nonneg fun j _ => mul_nonneg (R.birth i j).coe_nonneg
      (add_nonneg (mul_nonneg (v i).coe_nonneg (w j).coe_nonneg)
        (mul_nonneg (v j).coe_nonneg (w i).coe_nonneg))

/-- Given finitely many types, nonnegative weights `h` summing to one, and arbitrary real
values `g`, the root-weighted sum is `∑ᵢ hᵢ gᵢ`. For nonnegative root-edge densities at the
age of the origin, this is the root mixture; the definition alone imposes no sign on `g`.

Sources: Kühnert et al. (2016), “The Probability Density f of a Tree”, doi:10.1093/molbev/msw064. -/
def rootWeightedSum [Fintype ι] (h : {w : ι → ℝ≥0 // ∑ i, w i = 1}) (g : ι → ℝ) : ℝ :=
  ∑ i, (h.val i : ℝ) * g i

/-- For finitely many types with nonnegative root-type weights summing to one, the root
mixture is nonnegative if the supplied root-edge value is nonnegative for every type.

Sources: derived here from Kühnert et al. (2016), “The Probability Density f of a Tree”,
doi:10.1093/molbev/msw064. -/
theorem rootDensity_nonneg [Fintype ι] (h : {w : ι → ℝ≥0 // ∑ i, w i = 1}) {g : ι → ℝ}
    (hg : ∀ i, 0 ≤ g i) : 0 ≤ rootWeightedSum h g :=
  Finset.sum_nonneg fun i _ => mul_nonneg (h.val i).coe_nonneg (hg i)

/-- A real-vector trajectory `p` satisfies the deterministic no-sample ODE on a finite-type
skyline if its coordinates at age zero are `1 - ρᵢ` (one without present sampling) and its
derivative within each closed age interval equals the field in equation (2). Using one function
at every knot matches its values, not necessarily its derivatives. This predicate is an ODE
condition, not a claim that `p` is a probability under a branching-process law.

Sources: Kühnert et al. (2016), equation (2), doi:10.1093/molbev/msw064; `1-ρᵢ` is the
complement of present sampling, generalizing the printed terminal value one. -/
def Skyline.IsNoSampleSolution [Fintype ι] (S : Skyline ι n) (p : ℝ → ι → ℝ) : Prop :=
  (p 0 = fun i => 1 - (S.present i : ℝ)) ∧ ∀ k : Fin n,
    IsIntegralCurveOn p (fun _ => (S.rates k).noSampleField) (Icc (S.age k.castSucc) (S.age k.succ))

private theorem noSample_inward [Fintype ι] (R : Rates ι) (p : ι → ℝ)
    (hp : p ∈ Icc (0 : ι → ℝ) 1) (i : ι) :
    (p i = 0 → 0 ≤ R.noSampleField p i) ∧ (p i = 1 → R.noSampleField p i ≤ 0) := by
  constructor
  · intro hi
    simp only [Rates.noSampleField, hi, mul_zero, zero_mul, Finset.sum_const_zero, zero_add]
    exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (R.migration i j).coe_nonneg
      (hp.1 j)) (R.death i).coe_nonneg
  · intro hi
    have hb : (∑ j, (R.birth i j : ℝ) * p j) ≤ ∑ j, (R.birth i j : ℝ) :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (R.birth i j).coe_nonneg (hp.2 j)
    have hm : (∑ j, (R.migration i j : ℝ) * p j) ≤ ∑ j, (R.migration i j : ℝ) :=
      Finset.sum_le_sum fun j _ => mul_le_of_le_one_right (R.migration i j).coe_nonneg (hp.2 j)
    simp only [Rates.noSampleField, Rates.totalRate, hi, mul_one, Finset.sum_add_distrib]
    linarith [(R.sampling i).coe_nonneg]

private lemma noSample_locallyLipschitz [Fintype ι] (R : Rates ι) :
    LocallyLipschitz R.noSampleField := by
  have hC : ContDiff ℝ 1 R.noSampleField := by
    refine contDiff_pi.mpr fun i => ?_
    unfold Rates.noSampleField
    fun_prop
  exact hC.locallyLipschitz

/-- For a finite type space, any constant nonnegative rates, starting age `a` and starting
vector in the unit box, there exists a no-sample solution at all ages at least `a`, which
remains in the box. The solution is for the original quadratic field.

Sources: derived here from Kühnert et al. (2016), equation (2), doi:10.1093/molbev/msw064. -/
theorem Rates.exists_noSample_solution [Fintype ι] (R : Rates ι) (a : ℝ) {p₀ : ι → ℝ}
    (h₀ : p₀ ∈ Icc (0 : ι → ℝ) 1) :
    ∃ p : ℝ → ι → ℝ, p a = p₀ ∧ (∀ t ∈ Ici a, p t ∈ Icc (0 : ι → ℝ) 1) ∧
      ∀ t ∈ Ici a, HasDerivAt p (R.noSampleField (p t)) t := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : ι → ℝ) 1)) (noSample_locallyLipschitz R).locallyLipschitzOn
  exact MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc (fun _ => zero_le_one)
    hK (noSample_inward R) a h₀

/-- On any closed age interval, every integral curve of the finite-type no-sample field
starting in the coordinatewise unit box stays in that box. Rates are nonnegative, and the
field is evaluated without clamping the solution or assuming that later values are probabilities.

Sources: derived here from Kühnert et al. (2016), equation (2), doi:10.1093/molbev/msw064. -/
theorem Rates.noSample_mem_unitBox [Fintype ι] (R : Rates ι) {a b : ℝ} {p : ℝ → ι → ℝ}
    (hp : IsIntegralCurveOn p (fun _ => R.noSampleField) (Icc a b))
    (ha : p a ∈ Icc (0 : ι → ℝ) 1) : MapsTo p (Icc a b) (Icc (0 : ι → ℝ) 1) := by
  exact MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward (fun _ => zero_le_one)
    (noSample_locallyLipschitz R) (noSample_inward R) hp ha

/-- For a finite-type skyline, every solution of the backward no-sample equation stays in
`[0,1]` coordinatewise from the present through the origin, including every rate-change knot.
The sole boundary data are the complements of the type-specific present sampling probabilities.

Sources: derived here from Kühnert et al. (2016), equation (2), doi:10.1093/molbev/msw064. -/
theorem Skyline.IsNoSampleSolution.mem_unitBox [Fintype ι] {S : Skyline ι n} {p : ℝ → ι → ℝ}
    (h : S.IsNoSampleSolution p) : MapsTo p (Icc 0 (S.age (Fin.last n)))
      (Icc (0 : ι → ℝ) 1) := by
  have h0 : p 0 ∈ Icc (0 : ι → ℝ) 1 := by
    rw [h.1]
    exact ⟨fun i => sub_nonneg.mpr (S.present i).property.2,
      fun i => sub_le_self 1 (S.present i).property.1⟩
  have step (j : Fin (n + 1)) : MapsTo p (Icc 0 (S.age j)) (Icc (0 : ι → ℝ) 1) := by
    induction j using Fin.induction with
    | zero => simpa [S.age_zero, MapsTo] using h0
    | succ k ih =>
      intro t ht
      have hk : 0 ≤ S.age k.castSucc := S.age_zero ▸ S.age_strictMono.monotone (Fin.zero_le _)
      by_cases hle : t ≤ S.age k.castSucc
      · exact ih ⟨ht.1, hle⟩
      · exact (S.rates k).noSample_mem_unitBox (h.2 k) (ih ⟨hk, le_rfl⟩)
          ⟨le_of_not_ge hle, ht.2⟩
  exact step (Fin.last n)

private def coupledField [Fintype ι] (R : Rates ι) (x : Sum ι ι → ℝ) : Sum ι ι → ℝ :=
  Sum.elim (R.noSampleField (fun j => x (.inl j)))
    (R.densityField (fun j => x (.inl j)) (fun j => x (.inr j)))

/-- On a finite type space and one closed age interval, suppose `p` solves the no-sample
ODE and `g` solves the tip-typed edge ODE along `p`, with both starting vectors nonnegative.
Then `g` stays nonnegative throughout that interval. No upper bound on `g` is required.

Sources: derived here from Kühnert et al. (2016), equations (1)–(2), doi:10.1093/molbev/msw064. -/
theorem Rates.density_nonneg [Fintype ι] (R : Rates ι) {a b : ℝ} {p g : ℝ → ι → ℝ}
    (hp : IsIntegralCurveOn p (fun _ => R.noSampleField) (Icc a b))
    (hg : IsIntegralCurveOn g (fun t => R.densityField (p t)) (Icc a b))
    (hp₀ : 0 ≤ p a) (hg₀ : 0 ≤ g a) {t : ℝ} (ht : t ∈ Icc a b) : 0 ≤ g t := by
  let x : ℝ → Sum ι ι → ℝ := fun s => Sum.elim (p s) (g s)
  have hc : ContDiff ℝ 1 (coupledField R) := by
    apply contDiff_pi.mpr
    rintro (i | i) <;> simp only [coupledField, Sum.elim_inl, Sum.elim_inr,
      Rates.noSampleField, Rates.densityField] <;> fun_prop
  have hx : ∀ s ∈ Icc a b, HasDerivWithinAt x (coupledField R (x s)) (Icc a b) s := by
    intro s hs
    apply hasDerivWithinAt_pi.mpr
    rintro (i | i)
    · exact hasDerivWithinAt_pi.mp (hp s hs) i
    · exact hasDerivWithinAt_pi.mp (hg s hs) i
  have hn := MathlibExt.Analysis.ODE.preserves_nonnegative_of_lipschitzOnWith_of_inward
    (f := fun _ => coupledField R) ordConnected_Icc (by
      intro s _ u _ _ B
      obtain ⟨L, hL⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
        (isCompact_closedBall (0 : Sum ι ι → ℝ) B) hc.locallyLipschitz.locallyLipschitzOn
      exact ⟨L, fun _ _ => hL⟩) (by
      intro s _ y hy z hz
      cases z with
      | inl i =>
        simp only [coupledField, Sum.elim_inl, Rates.noSampleField, hz, mul_zero, zero_mul,
          Finset.sum_const_zero, zero_add]
        exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (R.migration i j).coe_nonneg
          (hy (.inl j))) (R.death i).coe_nonneg
      | inr i =>
        simp only [coupledField, Sum.elim_inr, Rates.densityField, hz, mul_zero,
          Finset.sum_const_zero, zero_add, add_zero]
        exact add_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (R.migration i j).coe_nonneg
          (hy (.inr j))) (Finset.sum_nonneg fun j _ => mul_nonneg
            (mul_nonneg (R.birth i j).coe_nonneg (hy (.inl i))) (hy (.inr j)))) hx
    (left_mem_Icc.mpr (ht.1.trans ht.2)) (fun z => by cases z with
      | inl i => exact hp₀ i
      | inr i => exact hg₀ i) t ht ht.1
  exact fun i => hn (.inr i)

/-- For a single type the no-sample and edge-density backward fields reduce to the scalar
Riccati polynomial `μ - (λ+μ+ψ)p + λp²` and its linearization
`(2λp - (λ+μ+ψ))g`. The rates are nonnegative, migration is zero on the diagonal, and
`p,g` may have arbitrary real values.

Sources: derived here from Kühnert et al. (2016), equations (1)–(2), doi:10.1093/molbev/msw064. -/
theorem Rates.singleType_fields [Fintype ι] [Unique ι] (R : Rates ι) (p g : ι → ℝ) (i : ι) :
    R.noSampleField p i = R.death i - ((R.birth i i : ℝ) + R.death i + R.sampling i) * p i +
      R.birth i i * (p i) ^ 2 ∧
    R.densityField p g i = (2 * R.birth i i * p i -
      ((R.birth i i : ℝ) + R.death i + R.sampling i)) * g i := by
  have hi : i = default := Subsingleton.elim _ _
  subst i
  constructor <;> simp [Rates.noSampleField, Rates.densityField, Rates.totalRate,
    R.migration_self, Finset.univ_unique] <;> ring

end Domains.Biology.Phylogenetics.MultitypeBirthDeath
