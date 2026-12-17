/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Linkage
public import Domains.Biology.PopulationGenetics.Selection
public import MathlibExt.Probability.BinaryTableCoordinates
public import Mathlib.Analysis.Calculus.Deriv.Basic
import MathlibExt.Analysis.ODE.PolyhedralInvariant
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Two-locus selection toward opposite optima in two demes

In Geroldinger and Bürger's haploid model, deme `false` is α (optimum `-P`) and deme `true` is β
(optimum `P`). In a gamete the two Boolean coordinates mark the presence of `A` and `B`.
Selection acts on the additive genotypic value, not independently on the two alleles.
The time and rates in the vector field are continuous: neither `m` nor `r` is a probability.
-/

@[expose] public section

namespace TwoLocusTwoDemeSelection

open MathlibExt.Biology.PopulationGenetics Linkage
open MathlibExt.Analysis.ODE
open Set
open scoped NNReal

/-- The haploid population is a pair of four-cell tables indexed by gametes: `true` denotes
`A` or `B` at the respective locus. Deme `false` is α and `true` is β. This ambient vector
space includes signed tables; admissible frequencies belong to `stateSpace`.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §2.1. -/
abbrev Population := Bool → Bool × Bool → ℝ

/-- In each of two demes, the four gamete frequencies are nonnegative and sum to one.
There is no constraint relating the two tables; the state space is the product of two simplices.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, following (2.7). -/
def stateSpace : Set Population := {x | ∀ k, (∀ g, 0 ≤ x k g) ∧ ∑ g, x k g = 1}

/-- The additive allelic effects have magnitudes `a ≥ b > 0`, `a+b=1`; the deme optima
are `-P` and `P`, where `0 ≤ P ≤ 1`. The quadratic fitness has intensity `s > 0` and
arbitrary real baseline `w₀`. Rates are supplied separately to `field`.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.1), (2.2), (2.5). -/
structure Landscape where
  /-- Major locus effect magnitude `a`, at least the positive minor effect.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §2.1. -/
  a : ℝ
  /-- Minor locus effect magnitude `b`, positive and no larger than `a`.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §2.1. -/
  b : ℝ
  /-- Both loci affect the trait: the smaller effect is strictly positive.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.5). -/
  b_pos : 0 < b
  /-- Locus `A` is major: `b ≤ a`, with equal effects allowed.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.5). -/
  b_le_a : b ≤ a
  /-- The two effect magnitudes sum to one.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §2.1. -/
  total : a + b = 1
  /-- The optimum in β satisfies `0 ≤ P ≤ 1`; the optimum in α is `-P`.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.2b) and §2.1. -/
  P : ℝ
  /-- The optimum in β lies in the closed interval from zero to one.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §2.1. -/
  P_mem : P ∈ Icc 0 1
  /-- Strength of quadratic selection, with `s > 0`.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.1). -/
  s : ℝ
  /-- Selection strength is strictly positive.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.1). -/
  s_pos : 0 < s
  /-- Constant baseline Malthusian fitness, with no positivity restriction.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.1). -/
  w₀ : ℝ

/-- For a landscape with major and minor effect magnitudes `a ≥ b > 0` summing to one,
the value of a haplotype is the sum of its signed effects, negative on `A` and `B`.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §2.1 preceding (2.5). -/
def trait (L : Landscape) (g : Bool × Bool) : ℝ :=
  (if g.1 then -L.a else L.a) + (if g.2 then -L.b else L.b)

/-- In a landscape with `a ≥ b > 0`, `a+b=1`, `s>0` and `0 ≤ P ≤ 1`, the Malthusian
fitness of gamete `g` is `w₀ - s (G-Pₖ)²`, with additive value `G` and `Pₖ = -P` in α,
`Pₖ = P` in β. Fitness can be negative.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.1), (2.2b), (2.6). -/
def fitness (L : Landscape) (k : Bool) (g : Bool × Bool) : ℝ :=
  L.w₀ - L.s * (trait L g - (if k then L.P else -L.P)) ^ 2

/-- With major and minor effects `a ≥ b > 0` summing to one, the major effect is
`1/(1+κ)` for `κ=b/a`.
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.5). -/
theorem major_eq_threshold (L : Landscape) : L.a = 1 / (1 + L.b / L.a) := by
  have ha := L.b_pos.trans_le L.b_le_a
  have hd : 0 < 1 + L.b / L.a := add_pos zero_lt_one (div_pos L.b_pos ha)
  apply (eq_div_iff hd.ne').2
  rw [mul_add, mul_one, mul_div_cancel₀ _ ha.ne']
  exact L.total

/-- For opposite optima `±P`, `0 ≤ P ≤ 1`, intensity `s>0`, and effects `a ≥ b > 0` with
`a+b=1`, the α fitnesses decrease weakly from `AB` through `Ab`, `aB`, `ab`, with strict
inequality between the endpoints, exactly when `P ≥ a = 1/(1+b/a)`.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §3.1, (3.5). -/
theorem directional_iff (L : Landscape) :
    (fitness L false (true, true) ≥ fitness L false (true, false) ∧
      fitness L false (true, false) ≥ fitness L false (false, true) ∧
      fitness L false (false, true) ≥ fitness L false (false, false) ∧
      fitness L false (true, true) > fitness L false (false, false)) ↔ L.a ≤ L.P := by
  have h₁ : fitness L false (true, true) - fitness L false (true, false) =
      (4 * L.s * L.b) * (L.P - L.a) := by simp [fitness, trait]; ring
  have h₂ : fitness L false (true, false) - fitness L false (false, true) =
      4 * L.s * L.P * (L.a - L.b) := by simp [fitness, trait]; ring
  have h₃ : fitness L false (false, true) - fitness L false (false, false) =
      4 * L.s * L.b * (L.P + L.a) := by simp [fitness, trait]; ring
  have h₄ : fitness L false (true, true) - fitness L false (false, false) =
      4 * L.s * L.P * (L.a + L.b) := by simp [fitness, trait]; ring
  have hs := L.s_pos
  have hb := L.b_pos
  have ha := hb.trans_le L.b_le_a
  have hpos : 0 < 4 * L.s * L.b := by positivity
  constructor
  · intro h
    have hh := sub_nonneg.mpr h.1
    rw [h₁, mul_nonneg_iff_of_pos_left hpos] at hh
    exact sub_nonneg.mp hh
  · intro h
    have hp : 0 < L.P := ha.trans_le h
    have hab := sub_nonneg.mpr L.b_le_a
    have hPa := sub_nonneg.mpr h
    refine ⟨sub_nonneg.mp ?_, sub_nonneg.mp ?_, sub_nonneg.mp ?_, sub_pos.mp ?_⟩
    · rw [h₁]; positivity
    · rw [h₂]; positivity
    · rw [h₃]; positivity
    · rw [h₄]; positivity

/-- In one deme with haploid fitness vector `w`, rate `r ≥ 0` and table `x`, the field is
`xᵢ(wᵢ-Σⱼxⱼwⱼ) - ηᵢ r D`, with `η=+1` for coupling and `-1` for repulsion gametes, and
`D=x_AB x_ab-x_Ab x_aB`. Its biological domain is the nonnegative tables of total one.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.7) at zero migration. -/
noncomputable def localField (w : Bool × Bool → ℝ) (r : ℝ≥0) (x : Bool × Bool → ℝ)
    (g : Bool × Bool) : ℝ :=
  x g * (w g - Selection.meanFitness x w) -
    (if g.1 = g.2 then 1 else -1) * (r : ℝ) * linkageDiseq x

/-- The two-deme haploid vector field at a population `x`: for a quadratic landscape with
opposite optima, add to each local selection–recombination component the migration flux
`m (x_{g,k*} - x_{g,k})`, for common continuous rates `m,r ≥ 0`. Its frequency domain is
`stateSpace`, but the polynomial formula extends to every pair of real tables.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.1)–(2.2), (2.7). -/
noncomputable def field (L : Landscape) (r m : ℝ≥0) (x : Population) (k : Bool)
    (g : Bool × Bool) : ℝ := localField (fitness L k) r (x k) g + m * (x (!k) g - x k g)

/-- For every quadratic landscape, recombination rate `r ≥ 0` and pair of real tables, setting
migration to zero gives the product of the two single-deme selection–recombination fields.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §3, preceding §3.1. -/
theorem field_zero_migration (L : Landscape) (r : ℝ≥0) (x : Population) :
    field L r 0 x = fun k => localField (fitness L k) r (x k) := by
  funext k g
  simp [field]

/-- For any quadratic landscape and nonnegative rates, the two-deme field commutes with
simultaneously exchanging demes and complementing both alleles. In particular, on a population
fixed by this involution the field has the same symmetry. No sign bounds on the tables are needed.
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002,
(2.6)–(2.7) and §6.2, (6.14). -/
theorem field_reflect (L : Landscape) (r m : ℝ≥0) (x : Population) (k : Bool) (g : Bool × Bool) :
    field L r m (fun j h => x (!j) (!h.1, !h.2)) k g = field L r m x (!k) (!g.1, !g.2) := by
  have hw (j : Bool) (h : Bool × Bool) : fitness L j h = fitness L (!j) (!h.1, !h.2) := by
    obtain ⟨u, v⟩ := h
    cases j <;> cases u <;> cases v <;> dsimp [fitness, trait] <;> ring
  have hmean : Selection.meanFitness (fun h => x (!k) (!h.1, !h.2)) (fitness L k) =
      Selection.meanFitness (x (!k)) (fitness L (!k)) := by
    simp only [Selection.meanFitness, sum_four]
    rw [hw k (true, true), hw k (true, false), hw k (false, true), hw k (false, false)]
    simp only [Bool.not_true, Bool.not_false]
    ring
  have hD : linkageDiseq (fun h => x (!k) (!h.1, !h.2)) = linkageDiseq (x (!k)) := by
    simp [linkageDiseq]
    ring
  rw [field, field, localField, localField, hmean, hD, hw k g]
  obtain ⟨u, v⟩ := g
  cases u <;> cases v <;> simp

/-- On a mirrored pair of demes (`x_β(g) = x_α(g*)`, where `g*` complements both alleles),
the model reduces to the α field with migration `m (x_α(g*) - x_α(g))`; the β derivative is
the same reduced field at the complementary gamete. Valid for every real table `y=x_α`,
quadratic landscape with opposite optima, and rates `r,m ≥ 0`.
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002,
(2.7), (5.6), (6.14). -/
theorem field_mirrored_demes (L : Landscape) (r m : ℝ≥0) (y : Bool × Bool → ℝ) :
    let x : Population := fun k g => if k then y (!g.1, !g.2) else y g
    let v g := localField (fitness L false) r y g + m * (y (!g.1, !g.2) - y g)
    field L r m x = fun k g => if k then v (!g.1, !g.2) else v g := by
  let x : Population := fun k g => if k then y (!g.1, !g.2) else y g
  have hx : (fun j h => x (!j) (!h.1, !h.2)) = x := by
    funext j ⟨a, b⟩
    cases j <;> simp [x]
  funext k g
  cases k with
  | false => rfl
  | true =>
    have h := field_reflect L r m x true g
    rw [hx] at h
    exact h

/-- In a population on the product of simplices, the gamete field sums to zero in each deme
for every quadratic landscape and nonnegative recombination and migration rates.
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.7). -/
theorem sum_field (L : Landscape) (r m : ℝ≥0) {x : Population} (hx : x ∈ stateSpace) (k : Bool) :
    ∑ g, field L r m x k g = 0 := by
  have hmass {j : Bool} : ∑ g, x j g = 1 := (hx j).2
  have hη : (∑ g : Bool × Bool, (if g.1 = g.2 then (1 : ℝ) else -1) * r * linkageDiseq (x k))
      = 0 := by rw [sum_four]; norm_num
  have hsel : (∑ g, x k g * ((fitness L k) g - Selection.meanFitness (x k) (fitness L k))) = 0 := by
    simp [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hx k).2, Selection.meanFitness]
  simp only [field, localField, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hη, hsel, hmass, sub_self, mul_zero, add_zero]

/-- At a missing gamete in an admissible population, its component of the vector field is
nonnegative for all landscapes and `r,m ≥ 0`: recombination and immigration can supply it.
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.7). -/
theorem field_nonneg_of_zero (L : Landscape) (r m : ℝ≥0) {x : Population} (hx : x ∈ stateSpace)
    (k : Bool) (g : Bool × Bool) (hg : x k g = 0) : 0 ≤ field L r m x k g := by
  have hrec := recombine_eq_sub (hx k).2 1 g
  have hn := recombine_nonneg (hx k).1 (r := 1) zero_le_one le_rfl g
  rw [field, localField, hg, zero_mul, sub_zero, zero_sub]
  apply add_nonneg _ (mul_nonneg m.coe_nonneg ((hx (!k)).1 g))
  convert mul_nonneg r.coe_nonneg hn using 1
  rw [hrec, hg]
  ring

private noncomputable def coord (k : Bool) (g : Bool × Bool) : Population →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj g : (Bool × Bool → ℝ) →L[ℝ] ℝ).comp
    (ContinuousLinearMap.proj k : Population →L[ℝ] (Bool × Bool → ℝ))

private noncomputable def face : Bool × ((Bool × Bool) ⊕ Bool) → Population →L[ℝ] ℝ
  | (k, .inl g) => -coord k g
  | (k, .inr true) => ∑ g, coord k g
  | (k, .inr false) => -(∑ g, coord k g)

private def bound : Bool × ((Bool × Bool) ⊕ Bool) → ℝ
  | (_, .inl _) => 0
  | (_, .inr true) => 1
  | (_, .inr false) => -1

private theorem space_poly : stateSpace = polyhedron face bound := by
  ext x
  change (∀ k, (∀ g, 0 ≤ x k g) ∧ ∑ g, x k g = 1) ↔ ∀ j, face j x ≤ bound j
  constructor
  · rintro hx ⟨k, g | b⟩
    · exact neg_nonpos.mpr ((hx k).1 g)
    · cases b <;> simp [face, bound, coord, (hx k).2]
  · intro h k
    refine ⟨fun g => neg_nonpos.mp (h (k, .inl g)), le_antisymm ?_ ?_⟩
    · simpa [face, bound, coord] using h (k, .inr true)
    · simpa [face, bound, coord] using h (k, .inr false)

/-- Every solution of (2.7) on `[a,b]` that starts at `a` with four nonnegative frequencies
summing to one in each deme stays in the product of the simplices throughout `[a,b]`. The
landscape has opposite optima, positive intensity and positive normalized effects; `r,m ≥ 0`.
Sources: derived here for Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.7),
by Nagumo's polyhedral invariance criterion. -/
theorem simplex_invariant (L : Landscape) (r m : ℝ≥0) {a b : ℝ} {u : ℝ → Population}
    (hu : ∀ t ∈ Icc a b, HasDerivWithinAt u (field L r m (u t)) (Icc a b) t)
    (h₀ : u a ∈ stateSpace) : MapsTo u (Icc a b) stateSpace := by
  have hs : ContDiff ℝ 1 (field L r m) := by
    refine contDiff_pi.2 fun k => contDiff_pi.2 fun g => ?_
    unfold field localField Selection.meanFitness linkageDiseq
    fun_prop
  rw [space_poly] at h₀ ⊢
  apply mapsTo_polyhedron hs.locallyLipschitz ?_ hu h₀
  rintro x hx ⟨k, g | b⟩ hk
  · rw [← space_poly] at hx
    apply neg_nonpos.mpr
    exact field_nonneg_of_zero L r m hx k g (neg_eq_zero.mp hk)
  · have hz := sum_field L r m (space_poly.symm ▸ hx) k
    cases b <;> simp [face, coord, hz]

/-- In either deme, let `p,q` be the two allele frequencies, `D=x_AB-pq` the disequilibrium,
and `p*,q*,D*` the corresponding coordinates of the other deme. Write `x_AB=pq+D`,
`u=w_Ab-w_ab`, `v=w_aB-w_ab`, and `e=w_Ab+w_aB-w_AB-w_ab` for the local haplotype frequency
and fitness contrasts. Summing the gamete field over each allele and differentiating `D` gives

* `ṗ = u p(1-p) + v D - e (1-p) x_AB + m (p*-p)`,
* `q̇ = v q(1-q) + u D - e (1-q) x_AB + m (q*-q)`,
* `Ḋ = [u(1-2p) + v(1-2q)] D - e x_AB [(1-p)(1-q)-D] - r D + m [D*-D + (p*-p)(q*-q)]`.

These identities hold for all real coordinates with `r,m ≥ 0` and local quadratic fitnesses
of intensity `s > 0`, opposite optima `±P` (`0 ≤ P ≤ 1`), and effects `a ≥ b > 0`, `a+b=1`.
The coordinates represent frequencies exactly when their reconstructed cells are nonnegative.
Sources: derived here from Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002,
(2.3), (2.7). -/
theorem projected_field (L : Landscape) (r m : ℝ≥0) (p q d : Bool → ℝ) (k : Bool) :
    let x j := BinaryTable.ofMargins (p j) (q j) (d j)
    let f := field L r m x k
    let dp := alleleFreqFst f true
    let dq := alleleFreqSnd f true
    let w := fitness L k
    let u := w (true, false) - w (false, false)
    let v := w (false, true) - w (false, false)
    let e := w (true, false) + w (false, true) - w (true, true) - w (false, false)
    dp = u * p k * (1 - p k) + v * d k - e * (1 - p k) * x k (true, true) + m * (p (!k) - p k) ∧
      dq = v * q k * (1 - q k) + u * d k - e * (1 - q k) * x k (true, true) + m * (q (!k) - q k) ∧
      f (true, true) - dp * q k - p k * dq = (u * (1 - 2*p k) + v * (1 - 2*q k)) * d k -
        e * x k (true, true) * ((1 - p k) * (1 - q k) - d k) - r * d k +
        m * (d (!k) - d k + (p (!k) - p k) * (q (!k) - q k)) := by
  simp only [alleleFreqFst, alleleFreqSnd, Fintype.sum_bool, field, localField,
    Selection.meanFitness, sum_four, linkageDiseq, BinaryTable.ofMargins]
  norm_num
  exact ⟨by ring, by ring, by ring⟩

/-- In either deme of an admissible population, the two allele frequencies and the gametic
linkage disequilibrium reconstruct the actual four gamete frequencies by (2.3).
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, (2.3a,b). -/
theorem recover_deme {x : Population} (hx : x ∈ stateSpace) (k : Bool) :
    BinaryTable.ofMargins (alleleFreqFst (x k) true) (alleleFreqSnd (x k) true)
      (linkageDiseq (x k)) = x k := by
  have h := BinaryTable.ofMargins_eq (x k) (sum_four (x k) ▸ (hx k).2)
  simpa [alleleFreqFst, alleleFreqSnd, Fintype.sum_bool, linkageDiseq, add_comm] using h

/-- A separate one-generation haploid life cycle: select with relative viabilities `v`,
recombine the selected gametes at fraction `c`, then replace a fraction `μ` of each deme by
migrants from the other. Its frequency interpretation requires simplex input, positive
viabilities, `0 ≤ c ≤ 1/2` and `0 ≤ μ ≤ 1`. These are not continuous-time Malthusian rates.
Sources: composed here from haploid selection and random mating with recombination
(Felsenstein, *Theoretical Evolutionary Genetics*, §VIII.2) and backward migration
(Bürger, doi:10.3934/dcdsb.2014.19.883, (7.15c)); compare Geroldinger and Bürger,
doi:10.1016/j.tpb.2014.03.002, discussion after (2.7). -/
noncomputable def generation (v : Population) (c μ : ℝ) (x : Population) : Population :=
  let y k := recombine c (Selection.select (x k) (v k))
  fun k g => (1 - μ) * y k g + μ * y (!k) g

/-- For positive relative viabilities in both demes and `c,μ ∈ [0,1]`, one generation of
selection, recombination, and migration preserves the product of simplices. The mathematical
bound on `c` includes the biological range `[0,1/2]`.
Sources: derived here for `generation`; Bürger, doi:10.3934/dcdsb.2014.19.883, (7.15c);
Felsenstein, *Theoretical Evolutionary Genetics*, §VIII.2. -/
theorem generation_mapsTo (v : Population) (hv : ∀ k g, 0 < v k g) {c μ : ℝ}
    (hc : c ∈ Icc 0 1) (hμ : μ ∈ Icc 0 1) : MapsTo (generation v c μ) stateSpace stateSpace := by
  intro x hx k
  have hsel (j : Bool) := Selection.sum_select
    (Selection.meanFitness_pos (hx j).1 (hx j).2 (hv j)).ne'
  have hy (j : Bool) := sum_recombine (hsel j) c
  have hn (j : Bool) := recombine_nonneg
    (Selection.select_nonneg (hx j).1 (hx j).2 (hv j)) hc.1 hc.2
  refine ⟨fun g => add_nonneg (mul_nonneg (sub_nonneg.mpr hμ.2) (hn k g))
    (mul_nonneg hμ.1 (hn (!k) g)), ?_⟩
  simp [generation, Finset.sum_add_distrib, ← Finset.mul_sum, hy]

private theorem selected_deriv {x : Bool × Bool → ℝ} (hx : ∑ g, x g = 1)
    (w : Bool × Bool → ℝ) (g : Bool × Bool) :
    HasDerivAt (fun t : ℝ => Selection.select x (fun h => 1 + t * w h) g)
      (x g * (w g - Selection.meanFitness x w)) 0 := by
  have hn (i : Bool × Bool) : HasDerivAt (fun t : ℝ => x i * (1 + t * w i)) (x i * w i) 0 :=
    ((hasDerivAt_mul_const (x := (0 : ℝ)) (w i)).const_add 1).const_mul _
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => hn i
  have h₀ : (∑ i, x i * (1 + (0 : ℝ) * w i)) = 1 := by simpa using hx
  convert (hn g).fun_div hd (by rw [h₀]; exact one_ne_zero) using 1
  · rfl
  · rw [h₀]
    simp [Selection.meanFitness, mul_sub]

private theorem mix_deriv (c : ℝ) {a b : ℝ → ℝ} {da : ℝ}
    (ha : HasDerivAt a da 0) (hb : DifferentiableAt ℝ b 0) :
    HasDerivAt (fun t => (1 - t * c) * a t + t * c * b t) (da + c * (b 0 - a 0)) 0 := by
  have hc := hasDerivAt_mul_const (x := (0 : ℝ)) c
  convert ((hc.const_sub 1).mul ha).add (hc.mul hb.hasDerivAt) using 1
  simp
  ring

/-- For a quadratic landscape `L` and rates `r,m ≥ 0`, let the relative viabilities be
`1+t wᵢₖ`, the recombination fraction `t r` and the migrant fraction `t m`. At `t=0` the
one-generation update has derivative equal to the continuous-time two-deme gamete field.
Only normalization of each input table is needed for the derivative; a biological generation
uses a nonnegative table and sufficiently small nonnegative `t`.
Sources: derived here from the weak-force interpretation of (2.7) in Geroldinger and Bürger
(2014), doi:10.1016/j.tpb.2014.03.002, §2.1, for the life cycle specified in `generation`. -/
theorem generation_deriv (L : Landscape) (r m : ℝ≥0) (x : Population)
    (hx : ∀ k, ∑ g, x k g = 1) :
    HasDerivAt (fun t : ℝ => generation (fun k g => 1 + t * fitness L k g) (t*r) (t*m) x)
      (field L r m x) 0 := by
  let y (t : ℝ) k := Selection.select (x k) (fun g => 1 + t * fitness L k g)
  let z (t : ℝ) k := recombine (t*r) (y t k)
  have hy₀ (k : Bool) : y 0 k = x k := by
    funext g
    simp [y, Selection.select, Selection.meanFitness, hx k]
  have hz₀ (k : Bool) : z 0 k = x k := by
    funext g
    simp [z, hy₀, recombine]
  have hz (k : Bool) (g : Bool × Bool) : HasDerivAt (fun t => z t k g)
      (localField (fitness L k) r (x k) g) 0 := by
    have hy := selected_deriv (hx k) (fitness L k)
    have ha := HasDerivAt.fun_sum (u := Finset.univ) fun b _ => hy (g.1, b)
    have hb := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => hy (a, g.2)
    have hprod : DifferentiableAt ℝ
        (fun t => alleleFreqFst (y t k) g.1 * alleleFreqSnd (y t k) g.2) 0 :=
      (ha.mul hb).differentiableAt
    have h := mix_deriv (r : ℝ) (hy g) hprod
    have hrec := recombine_eq_sub (hx k) 1 g
    simp only [recombine, sub_self, zero_mul, zero_add, one_mul, mul_one] at hrec
    convert h using 1
    · rfl
    · change localField (fitness L k) r (x k) g =
        x k g * (fitness L k g - Selection.meanFitness (x k) (fitness L k)) +
        r * (alleleFreqFst (y 0 k) g.1 * alleleFreqSnd (y 0 k) g.2 - y 0 k g)
      rw [hy₀, hrec, localField]
      ring
  refine hasDerivAt_pi.2 fun k => hasDerivAt_pi.2 fun g => ?_
  convert mix_deriv (m : ℝ) (hz k g) (hz (!k) g).differentiableAt using 1
  · rfl
  · simp only [field, hz₀]

/-- Under uniform selection (`P=0`) of intensity `s > 0` and recombination rate `r > 0`, put
`A=r/(16sab)` where `a+b=1` and `a ≥ b > 0` are the locus effects. In the absence of migration,
the law with both margins `1/2` and determinant `A-√(1/16+A²)` has all four frequencies
strictly positive and has zero gamete derivative in both demes. Here
`1/(ab)=(1+κ)²/κ` with `κ=b/a`. No stability or uniqueness assertion is made.
Sources: Geroldinger and Bürger (2014), doi:10.1016/j.tpb.2014.03.002, §3.1, (3.1). -/
theorem uniform_equilibrium (L : Landscape) (hP : L.P = 0) {r : ℝ≥0} (hr : 0 < r) :
    let A := (r : ℝ) / (16 * L.s * L.a * L.b)
    let d := A - Real.sqrt (1/16 + A^2)
    let x : Population := fun _ => BinaryTable.ofMargins (1/2) (1/2) d
    x ∈ stateSpace ∧ (∀ k g, 0 < x k g) ∧ ∀ k g, field L r 0 x k g = 0 := by
  let A := (r : ℝ) / (16 * L.s * L.a * L.b)
  let d := A - Real.sqrt (1/16 + A^2)
  let x : Population := fun _ => BinaryTable.ofMargins (1/2) (1/2) d
  change x ∈ stateSpace ∧ (∀ k g, 0 < x k g) ∧ ∀ k g, field L r 0 x k g = 0
  have ha := L.b_pos.trans_le L.b_le_a
  have hb := L.b_pos
  have hs := L.s_pos
  have hr' : 0 < (r : ℝ) := hr
  have hA : 0 < A := by dsimp [A]; positivity
  have hA' : A * (16 * L.s * L.a * L.b) = (r : ℝ) :=
    div_mul_cancel₀ _ (by positivity)
  have hsq := Real.sq_sqrt (show 0 ≤ 1/16 + A^2 by positivity)
  have hlow : -(1/4 : ℝ) < d := by
    have hlt : Real.sqrt (1/16 + A^2) < A + 1/4 :=
      (Real.sqrt_lt' (by positivity)).mpr (by nlinarith only [hA])
    dsimp [d]
    linarith
  have hneg : d < 0 := by
    exact sub_neg.mpr (Real.lt_sqrt_of_sq_lt (by linarith))
  have hpoly : 8 * L.s * L.a * L.b * (d^2 - 1/16) - (r : ℝ)*d = 0 := by
    have hd : d^2 - 1/16 = 2*A*d := by dsimp [d]; nlinarith only [hsq]
    rw [hd, ← hA']
    ring
  have hpos (k : Bool) (g : Bool × Bool) : 0 < x k g := by
    obtain ⟨u,v⟩ := g
    cases u <;> cases v <;> dsimp [x, BinaryTable.ofMargins] <;> linarith
  refine ⟨fun k => ⟨fun g => (hpos k g).le, ?_⟩, hpos, ?_⟩
  · rw [sum_four]
    exact (BinaryTable.ofMargins_coordinates (1/2 : ℝ) (1/2) d).1
  · rintro k ⟨u,v⟩
    cases k <;> cases u <;> cases v <;>
      norm_num [field, localField, Selection.meanFitness, sum_four, linkageDiseq, fitness, trait,
        hP, x, BinaryTable.ofMargins] <;>
      first | linear_combination hpoly | linear_combination -hpoly

end TwoLocusTwoDemeSelection
