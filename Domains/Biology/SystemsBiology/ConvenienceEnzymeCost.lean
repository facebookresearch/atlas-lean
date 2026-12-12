/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.SystemsBiology.SpecificFluxEnzymeCost
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.MetricSpace.Bounded
import MathlibExt.Analysis.Convex.GeometricExponential
import MathlibExt.Analysis.Convex.FinsetSum
import MathlibExt.Topology.MetricSpace.BoundaryMinimum
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.Ring

/-! # Enzyme cost in logarithmic concentrations

A monomial of concentrations becomes an exponential of a linear form in their logarithms.
Positive external factors can be included in the coefficients. Orient each used reaction in
its prescribed flux direction; a signed scale translates back to the original rate and flux.
The ordered, random, Theorell–Chance and ping-pong examples in the source use different sets
of denominator monomials. Strictness is a statement about which of their exponent directions
separate profiles, not a consequence of calling a rate law reversible.
-/

@[expose] public section

namespace MetabolicNetwork.SpecificFlux

open Set Real Filter
open scoped Topology NNReal

/-- A convenience rate law in a real vector space of log concentrations consists of a signed
scale, substrate and product log monomials, a nonnegative equilibrium coefficient, and a
nonempty finite list of denominator monomials with strictly positive coefficients. A log
monomial is a linear form; a term with exponent `L` at `y` has value `exp (L y)`.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–4. -/
structure ConvenienceRate (E : Type*) [AddCommGroup E] [Module ℝ E] where
  /-- Signed rate scale in the chosen reaction orientation; zero is allowed for an unused rate.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eqs. (7)–(9). -/
  scale : ℝ
  /-- Substrate log monomial `s(y)`; its concentration monomial is `exp (s(y))`.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, p. 1. -/
  substrate : E →ₗ[ℝ] ℝ
  /-- Product log monomial `p(y)`; its concentration monomial is `exp (p(y))`.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, p. 1. -/
  product : E →ₗ[ℝ] ℝ
  /-- Nonnegative coefficient `K` of the product monomial; `K = 0` allows irreversible kinetics.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, p. 1. -/
  equilibrium : ℝ≥0
  /-- Number of denominator terms beyond the first: there are `extraTerms + 1` terms in total.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–4. -/
  extraTerms : ℕ
  /-- Each denominator term consists of a strictly positive coefficient `c` and a log monomial
`L`; its contribution is `c exp (L(y))`.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–4. -/
  term : Fin (extraTerms + 1) → {c : ℝ // 0 < c} × (E →ₗ[ℝ] ℝ)

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- At log concentrations `y`, a convenience law with signed scale `u`, substrate and product
exponents `s,p`, nonnegative `K` and nonempty positive-coefficient denominator takes the value
`u (exp(s(y)) − K exp(p(y))) / ∑ᵢ cᵢ exp(Lᵢ(y))`. The external concentrations are fixed.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, p. 1. -/
noncomputable def ConvenienceRate.rateAtLog (l : ConvenienceRate E) (y : E) : ℝ :=
  l.scale * (exp (l.substrate y) - l.equilibrium * exp (l.product y)) /
    ∑ i, (l.term i).1.val * exp ((l.term i).2 y)

private abbrev drive (l : ConvenienceRate E) := l.product - l.substrate

private abbrev slope (l : ConvenienceRate E) (i : Fin (l.extraTerms + 1)) :=
  (l.term i).2 - l.substrate

private noncomputable def relativeDenom (l : ConvenienceRate E) (y : E) : ℝ :=
  ∑ i, (l.term i).1.val * exp (slope l i y)

private theorem relativeDenom_pos (l : ConvenienceRate E) (y : E) : 0 < relativeDenom l y :=
  Finset.sum_pos (fun i _ => mul_pos (l.term i).1.property (exp_pos _)) Finset.univ_nonempty

private theorem demand_eq (l : ConvenienceRate E) (v : ℝ) (y : E) :
    v / l.rateAtLog y = ((v / l.scale) * relativeDenom l y) /
      (1 - l.equilibrium * exp (drive l y)) := by
  have hE := (exp_pos (l.substrate y)).ne'
  have hden : (∑ i, (l.term i).1.val * exp ((l.term i).2 y)) =
      exp (l.substrate y) * relativeDenom l y := by
    rw [relativeDenom, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    simp only [slope, LinearMap.sub_apply, exp_sub]
    field_simp [hE]
  have hdrive : exp (l.substrate y) - l.equilibrium * exp (l.product y) =
      exp (l.substrate y) * (1 - l.equilibrium * exp (drive l y)) := by
    simp only [drive, LinearMap.sub_apply, exp_sub]
    field_simp [hE]
  rw [ConvenienceRate.rateAtLog, div_div_eq_mul_div, hden, hdrive]
  set D := 1 - l.equilibrium * exp (drive l y)
  calc
    _ = ((v * relativeDenom l y) * exp (l.substrate y)) /
        ((l.scale * D) * exp (l.substrate y)) := by congr 1 <;> ring
    _ = _ := by rw [mul_div_mul_right _ _ hE]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

variable {R : Type*} (A : R → ConvenienceRate E) (V : R → ℝ)

private abbrev domain := {y : E | Compatible (fun j => (A j).rateAtLog y) V}

private theorem mem_domain (hor : ∀ j, V j ≠ 0 → 0 < V j / (A j).scale) (y : E) :
    y ∈ domain A V ↔ ∀ j, V j ≠ 0 → (A j).equilibrium * exp (drive (A j) y) < 1 := by
  have hpos (j : R) (hj : V j ≠ 0) : 0 < V j / (A j).rateAtLog y ↔
      (A j).equilibrium * exp (drive (A j) y) < 1 := by
    rw [demand_eq, div_pos_iff_of_pos_left (mul_pos (hor j hj) (relativeDenom_pos _ _)), sub_pos]
  constructor
  · exact fun h j hj => (hpos j hj).mp (h j hj).2
  · intro h j hj
    have hp := (hpos j hj).mpr (h j hj)
    exact ⟨fun hz => by simp [hz] at hp, hp⟩

private theorem convex_domain (hor : ∀ j, V j ≠ 0 → 0 < V j / (A j).scale) :
    Convex ℝ (domain A V) := by
  intro x hx y hy a b ha hb hab
  apply (mem_domain A V hor _).2
  intro j hj
  have hc := (GeometricExponential.convexOn_exp_div_one_sub_mul_exp
    (0 : E →ₗ[ℝ] ℝ) (drive (A j)) (A j).equilibrium.coe_nonneg).1
  exact hc ((mem_domain A V hor x).1 hx j hj) ((mem_domain A V hor y).1 hy j hj) ha hb hab

private abbrev Pieces := (j : R) × Fin ((A j).extraTerms + 1)

private noncomputable def piece (t : Pieces A) (y : E) : ℝ :=
  (V t.1 / (A t.1).scale * ((A t.1).term t.2).1.val) *
    (exp (slope (A t.1) t.2 y) / (1 - (A t.1).equilibrium * exp (drive (A t.1) y)))

private theorem cost_eq_sum [Fintype R] (y : E) : enzymeCost (fun j => (A j).rateAtLog y) V =
    ∑ t : Pieces A, piece A V t y := by
  rw [Fintype.sum_sigma, enzymeCost]
  apply Finset.sum_congr rfl
  intro j _
  rw [demand_eq, relativeDenom, Finset.mul_sum, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  simp only [piece, div_eq_mul_inv]
  ring

private theorem convex_piece (hor : ∀ j, V j ≠ 0 → 0 < V j / (A j).scale) (t : Pieces A) :
    ConvexOn ℝ (domain A V) (piece A V t) := by
  have hD := convex_domain A V hor
  by_cases hj : V t.1 = 0
  · unfold piece
    simpa only [hj, zero_div, zero_mul] using (convexOn_const (0 : ℝ) hD)
  · have h := (GeometricExponential.convexOn_exp_div_one_sub_mul_exp
        (slope (A t.1) t.2) (drive (A t.1)) (A t.1).equilibrium.coe_nonneg).subset
        (fun y hy => (mem_domain A V hor y).1 hy t.1 hj) hD
    exact h.smul (mul_nonneg (hor t.1 hj).le ((A t.1).term t.2).1.property.le)

variable [Fintype R]

private theorem convex_cost_oriented (hor : ∀ j, V j ≠ 0 → 0 < V j / (A j).scale) :
    ConvexOn ℝ (domain A V) (fun y => enzymeCost (fun j => (A j).rateAtLog y) V) := by
  have hs := MathlibExt.Analysis.Convex.FinsetSum.convexOn_finset_sum (convex_domain A V hor)
    (g := piece A V) Finset.univ (fun i _ => convex_piece A V hor i)
  exact hs.congr fun y _ => (cost_eq_sum A V y).symm

private noncomputable def reverseLaw (l : ConvenienceRate E) : ConvenienceRate E :=
  { l with scale := -l.scale * l.equilibrium, substrate := l.product, product := l.substrate,
           equilibrium := l.equilibrium⁻¹ }

private theorem reverseLaw_rate (l : ConvenienceRate E) (hk : (l.equilibrium : ℝ) ≠ 0) (y : E) :
    (reverseLaw l).rateAtLog y = l.rateAtLog y := by
  simp only [ConvenienceRate.rateAtLog, reverseLaw, NNReal.coe_inv]
  congr 1
  field_simp [hk]
  ring

/-- **Convexity of enzyme cost in log concentrations.** For finitely many fixed signed fluxes
and convenience kinetics at fixed external concentrations, the cost `∑ⱼ Vⱼ/fⱼ(exp y)` is convex
on its exact compatibility domain: every used reaction has a nonzero rate and positive enzyme
demand. Each rate is a scaled difference of concentration monomials divided by a nonempty
positive-coefficient polynomial. Reverse fluxes, unused reactions, zero equilibrium coefficients
and an empty domain are all allowed. No orientation or convexity assumption is needed.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eq. (9), S1 Text, pp. 1–2. -/
theorem convexOn_enzymeCost_convenience :
    ConvexOn ℝ {y | Compatible (fun j => (A j).rateAtLog y) V}
      (fun y => enzymeCost (fun j => (A j).rateAtLog y) V) := by
  classical
  change ConvexOn ℝ (domain A V) _
  by_cases hne : (domain A V).Nonempty
  · obtain ⟨x, hx⟩ := hne
    let flip (j : R) := V j / (A j).scale < 0 ∧ ((A j).equilibrium : ℝ) ≠ 0
    let A' (j : R) := if flip j then reverseLaw (A j) else A j
    have heq (j : R) (y : E) : (A' j).rateAtLog y = (A j).rateAtLog y := by
      by_cases h : flip j
      · simpa only [A', ite_eq_left h] using reverseLaw_rate (A j) h.2 y
      · simp only [A', ite_eq_right h]
    have hor (j : R) (hj : V j ≠ 0) : 0 < V j / (A' j).scale := by
      have hp := (hx j hj).2
      rw [demand_eq] at hp
      rcases div_pos_iff.mp hp with ⟨h, _⟩ | ⟨h, hd⟩
      · have ht := (mul_pos_iff_of_pos_right (relativeDenom_pos _ _)).mp h
        have hh : ¬ flip j := fun hh => ht.not_gt hh.1
        simpa only [A', ite_eq_right hh] using ht
      · have ht : V j / (A j).scale < 0 := lt_of_not_ge fun hn =>
          (not_lt_of_ge (mul_nonneg hn (relativeDenom_pos (A j) x).le)) h
        have hk : ((A j).equilibrium : ℝ) ≠ 0 := by
          intro hz
          rw [hz, zero_mul, sub_zero] at hd
          exact (not_lt_of_ge zero_le_one) hd
        have hh : flip j := ⟨ht, hk⟩
        simp only [A', ite_eq_left hh, reverseLaw]
        rw [← div_div, div_neg]
        exact div_pos (neg_pos.mpr ht) (lt_of_le_of_ne (A j).equilibrium.coe_nonneg hk.symm)
    simpa only [domain, heq] using convex_cost_oriented A' V hor
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨convex_empty, by simp⟩

/-- Under the same finite, sign-oriented convenience kinetics, the enzyme cost is strictly convex
if every pair of different compatible log profiles is distinguished by a positive term of the
series: for some used reaction `j`, denominator term `i` and natural `n` with `Kⱼⁿ > 0`, the
linear form `Lⱼᵢ − sⱼ + n (pⱼ − sⱼ)` takes distinct values. This is the exponent-direction test;
it does not assert strictness for reactions or profiles failing the separation condition.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–4. -/
theorem strictConvexOn_enzymeCost_convenience (hor : ∀ j, V j ≠ 0 → 0 < V j / (A j).scale)
    (hsep : ∀ x, Compatible (fun j => (A j).rateAtLog x) V →
      ∀ y, Compatible (fun j => (A j).rateAtLog y) V → x ≠ y →
      ∃ j, V j ≠ 0 ∧ ∃ (i : Fin ((A j).extraTerms + 1)) (n : ℕ),
        0 < ((A j).equilibrium : ℝ) ^ n ∧
        let L := ((A j).term i).2 - (A j).substrate + (n : ℝ) • ((A j).product - (A j).substrate)
        L x ≠ L y) :
    StrictConvexOn ℝ {y | Compatible (fun j => (A j).rateAtLog y) V}
      (fun y => enzymeCost (fun j => (A j).rateAtLog y) V) := by
  refine ⟨convex_domain A V hor, fun x hx y hy hxy a b ha hb hab => ?_⟩
  obtain ⟨j, hj, i, n, hkn, hn⟩ := hsep x hx y hy hxy
  have ht := GeometricExponential.exp_div_one_sub_mul_exp_lt_chord (slope (A j) i) (drive (A j))
    (A j).equilibrium.coe_nonneg ((mem_domain A V hor x).1 hx j hj)
    ((mem_domain A V hor y).1 hy j hj) ha hb hab hkn hn
  have hlt : piece A V ⟨j, i⟩ (a • x + b • y) <
      a * piece A V ⟨j, i⟩ x + b * piece A V ⟨j, i⟩ y := by
    apply lt_of_lt_of_eq (mul_lt_mul_of_pos_left ht (mul_pos (hor j hj) ((A j).term i).1.property))
    simp only [piece]
    ring
  simp only [cost_eq_sum, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun t _ => (convex_piece A V hor t).2 hx hy ha.le hb.le hab)
    ⟨⟨j, i⟩, Finset.mem_univ _, hlt⟩

/-- A metabolite state is feasible when all its internal concentrations are strictly positive
and its rates, at fixed external concentrations, are compatible with the specified flux:
nonzero rate and positive enzyme demand on the support, with no restriction elsewhere.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eq. (9) and S1 Text, p. 1. -/
def metaboliteDomain {I R : Type*} (f : (I → ℝ) → R → ℝ) (V : R → ℝ) : Set (I → ℝ) :=
  {x | (∀ i, 0 < x i) ∧ Compatible (f x) V}

/-- **Attainment and uniqueness of enzyme-cost minimization.** Fix finite reaction and internal
metabolite sets, external concentrations, rate laws and a flux `V`. Suppose the positive,
compatible concentration domain is bounded and nonempty, each used rate is continuous there,
and `O(x) = ∑ⱼ Vⱼ/fⱼ(x)` tends to `+∞` along every sequence in the domain converging to an
excluded boundary point. A minimizing concentration exists. If `O(exp y)` is strictly convex
on the log domain, there is exactly one minimizing concentration. Boundedness is required in
the original concentrations; neither a bounded log domain nor a closed feasible set is required.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eq. (9), S1 Text, pp. 1–2;
attainment with the explicit boundedness and boundary conditions is derived here. -/
theorem exists_minimizer_enzymeCost {I : Type*} [Finite I] (f : (I → ℝ) → R → ℝ) (V : R → ℝ)
    (hb : Bornology.IsBounded (metaboliteDomain f V)) (hne : (metaboliteDomain f V).Nonempty)
    (hf : ∀ j, V j ≠ 0 → ContinuousOn (fun x => f x j) (metaboliteDomain f V))
    (hlim : ∀ z ∈ closure (metaboliteDomain f V) \ metaboliteDomain f V, ∀ u : ℕ → I → ℝ,
      (∀ n, u n ∈ metaboliteDomain f V) → Tendsto u atTop (𝓝 z) →
        Tendsto (fun n => enzymeCost (f (u n)) V) atTop atTop) :
    let D := metaboliteDomain f V
    let O := fun x => enzymeCost (f x) V
    let expVec := fun (y : I → ℝ) i => exp (y i)
    (∃ x ∈ D, IsMinOn O D x) ∧ (StrictConvexOn ℝ (expVec ⁻¹' D) (O ∘ expVec) →
      ∃! x, x ∈ D ∧ IsMinOn O D x) := by
  intro D O expVec
  let _ := Fintype.ofFinite I
  have hc : ContinuousOn O D := by
    change ContinuousOn (fun x => ∑ j, V j / f x j) D
    apply continuousOn_finsetSum
    intro j _
    by_cases h : V j = 0
    · simpa [h] using (continuousOn_const (c := (0 : ℝ)) (s := D))
    · exact continuousOn_const.div (hf j h) fun x hx => (hx.2 j h).1
  obtain ⟨x, hx, hm⟩ := hb.exists_isMinOn_of_boundary_blowup hne hc hlim
  refine ⟨⟨x, hx, hm⟩, fun hstrict => ⟨x, ⟨hx, hm⟩, ?_⟩⟩
  intro z hz
  let logVec := fun (w : I → ℝ) i => log (w i)
  have hel {w : I → ℝ} (hw : w ∈ D) : expVec (logVec w) = w := funext fun i => exp_log (hw.1 i)
  have hmem {w : I → ℝ} (hw : w ∈ D) : logVec w ∈ expVec ⁻¹' D := by
    change expVec (logVec w) ∈ D
    rwa [hel hw]
  have hmin {w : I → ℝ} (hw : w ∈ D) (hwmin : IsMinOn O D w) :
      IsMinOn (O ∘ expVec) (expVec ⁻¹' D) (logVec w) := by
    intro u hu
    change O (expVec (logVec w)) ≤ O (expVec u)
    rw [hel hw]
    exact hwmin hu
  have heq := hstrict.eq_of_isMinOn (hmin hz.1 hz.2) (hmin hx hm) (hmem hz.1) (hmem hx)
  exact (hel hz.1).symm.trans ((congrArg expVec heq).trans (hel hx))

end MetabolicNetwork.SpecificFlux
