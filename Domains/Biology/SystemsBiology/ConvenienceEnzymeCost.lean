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

omit [Fintype R] in
private theorem exists_orientation {x : E} (hx : x ∈ domain A V) :
    ∃ A' : R → ConvenienceRate E, (∀ j y, (A' j).rateAtLog y = (A j).rateAtLog y) ∧
      (∀ j, V j ≠ 0 → 0 < V j / (A' j).scale) ∧ ∀ j, A' j = A j ∨ A' j = reverseLaw (A j) := by
  classical
  let flip (j : R) := V j / (A j).scale < 0 ∧ ((A j).equilibrium : ℝ) ≠ 0
  let A' (j : R) := if flip j then reverseLaw (A j) else A j
  refine ⟨A', ?_, ?_, ?_⟩
  · intro j y
    by_cases h : flip j
    · simpa only [A', ite_eq_left h] using reverseLaw_rate (A j) h.2 y
    · simp only [A', ite_eq_right h]
  · intro j hj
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
  · intro j
    by_cases h : flip j <;> simp [A', h]

/-- **Convexity of enzyme cost in log concentrations.** For finitely many fixed signed fluxes
and convenience kinetics at fixed external concentrations, the cost `∑ⱼ Vⱼ/fⱼ(exp y)` is convex
on its exact compatibility domain: every used reaction has a nonzero rate and positive enzyme
demand. Each denominator is a finite nonempty sum `∑ᵢ cᵢ exp(Lᵢ(y))`, with `cᵢ > 0` and `Lᵢ`
real linear forms. The source's positive-coefficient polynomials are the special case with
nonnegative integer monomial exponents in the original concentrations. Reverse fluxes, unused
reactions, zero equilibrium coefficients and an empty domain are allowed.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eq. (9), S1 Text, pp. 1–2. -/
theorem convexOn_enzymeCost_convenience :
    ConvexOn ℝ {y | Compatible (fun j => (A j).rateAtLog y) V}
      (fun y => enzymeCost (fun j => (A j).rateAtLog y) V) := by
  change ConvexOn ℝ (domain A V) _
  by_cases hne : (domain A V).Nonempty
  · obtain ⟨x, hx⟩ := hne
    obtain ⟨A', heq, hor, _⟩ := exists_orientation A V hx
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

section Mechanisms

/-- The five reversible kinetic families distinguished by their denominator monomials. The random
family is the rapid-equilibrium case, not an arbitrary random binding law.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–9. -/
inductive ReversibleFamily where
  /-- Reversible uni-uni Michaelis–Menten kinetics.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–2. -/
  | michaelisMenten
  /-- Ordered substrate binding and product release.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, Theorem 1. -/
  | ordered
  /-- Random binding under the rapid-equilibrium assumption.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, p. 9. -/
  | rapidEquilibriumRandom
  /-- Thorell–Chance kinetics without a central complex.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, Lemma 2. -/
  | thorellChance
  /-- Ping-pong kinetics with equal numbers of substrates and products.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, Lemma 3. -/
  | pingPong

variable {I : Type*}

/-- A reactant slot `some i` selects the internal log concentration `yᵢ`; `none` is a fixed
external reactant, whose positive multiplicative factor is absorbed into the coefficients.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, Eq. (9) and S1 Text. -/
def reactantCoordinate : Option I → (I → ℝ) →ₗ[ℝ] ℝ
  | none => 0
  | some i => LinearMap.proj i

/-- The log monomial for a list of reactant slots is the sum of their internal log coordinates,
with multiplicity. The empty product and all fixed external factors have zero linear exponent.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–4. -/
noncomputable def reactantExponent : List (Option I) → (I → ℝ) →ₗ[ℝ] ℝ
  | [] => 0
  | a :: s => reactantCoordinate a + reactantExponent s

/-- Structural denominator signatures of reversible kinetics, with substrate list `s` and
product list `p` in release order. The two numerator exponents are the full reactant sums and
`K > 0`. A term means a denominator monomial with its positive coefficient; extra positive
terms are allowed. Michaelis–Menten requires `1,s₁,p₁`; ordered and Thorell–Chance require
all substrate prefixes and product suffixes, including `1`; rapid-equilibrium random contains
every substrate-only and product-only subproduct. For `M`-by-`M` ping-pong with `M ≥ 2`,
the terms are the products of all substrates except one and all products except one.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–9,
Theorem 1, Lemmas 2–3 and “Rapid Equilibrium Random Mechanism”. -/
def ConvenienceRate.HasFamilyTerms (l : ConvenienceRate (I → ℝ)) (family : ReversibleFamily)
    (s p : List (Option I)) : Prop :=
  l.substrate = reactantExponent s ∧ l.product = reactantExponent p ∧ 0 < l.equilibrium ∧
  let occurs := fun L => ∃ t, (l.term t).2 = L
  let prefixes := fun (w : List (Option I)) => ∀ n, occurs (reactantExponent (w.take n))
  match family with
  | .michaelisMenten => ∃ a b, s = [a] ∧ p = [b] ∧ occurs 0 ∧
      occurs (reactantCoordinate a) ∧ occurs (reactantCoordinate b)
  | .ordered | .thorellChance => prefixes s ∧ prefixes p.reverse
  | .rapidEquilibriumRandom =>
      (∀ w, w.Sublist s → occurs (reactantExponent w)) ∧
      (∀ w, w.Sublist p → occurs (reactantExponent w))
  | .pingPong => 2 ≤ s.length ∧ s.length = p.length ∧
      (∀ a ∈ s, occurs (reactantExponent s - reactantCoordinate a)) ∧
      (∀ a ∈ p, occurs (reactantExponent p - reactantCoordinate a))

private theorem eq_coords_of_prefix (s : List (Option I)) {x y : I → ℝ}
    (h : ∀ n, reactantExponent (s.take n) x = reactantExponent (s.take n) y) :
    ∀ a ∈ s, reactantCoordinate a x = reactantCoordinate a y := by
  induction s with
  | nil => simp
  | cons a s ih =>
    have ha : reactantCoordinate a x = reactantCoordinate a y := by
      simpa [reactantExponent] using h 1
    have hs (n : ℕ) : reactantExponent (s.take n) x = reactantExponent (s.take n) y := by
      simpa only [List.take_succ_cons, reactantExponent, LinearMap.add_apply, ha, add_right_inj]
        using h (n + 1)
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih hs b hb

private theorem exponent_difference (s : List (Option I)) {x y : I → ℝ} {t : ℝ}
    (h : ∀ a ∈ s, reactantCoordinate a x - reactantCoordinate a y = t) :
    reactantExponent s x - reactantExponent s y = (s.length : ℝ) * t := by
  induction s with
  | nil => simp [reactantExponent]
  | cons a s ih =>
    have ha := h a (by simp)
    have hs := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    simp only [reactantExponent, LinearMap.add_apply, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith

private theorem ping_coordinates (s p : List (Option I)) {x y : I → ℝ} (hp₂ : 2 ≤ p.length)
    (hs : ∀ a ∈ s, (reactantExponent s - reactantCoordinate a) x -
      (reactantExponent s - reactantCoordinate a) y = reactantExponent s x - reactantExponent s y)
    (hp : ∀ a ∈ p, (reactantExponent p - reactantCoordinate a) x -
      (reactantExponent p - reactantCoordinate a) y = reactantExponent s x - reactantExponent s y) :
    (∀ a ∈ s, reactantCoordinate a x = reactantCoordinate a y) ∧
      ∀ a ∈ p, reactantCoordinate a x = reactantCoordinate a y := by
  have hs' (a) (ha : a ∈ s) : reactantCoordinate a x = reactantCoordinate a y := by
    have h := hs a ha
    simp only [LinearMap.sub_apply] at h
    linarith
  have hS := exponent_difference s (x := x) (y := y) (t := 0) fun a ha => sub_eq_zero.mpr (hs' a ha)
  have hp' (a) (ha : a ∈ p) : reactantCoordinate a x - reactantCoordinate a y =
      reactantExponent p x - reactantExponent p y := by
    have h := hp a ha
    simp only [LinearMap.sub_apply] at h
    linarith [hS]
  have hP := exponent_difference p hp'
  have hlen : (1 : ℝ) < p.length := by exact_mod_cast hp₂
  have hz : ((p.length : ℝ) - 1) * (reactantExponent p x - reactantExponent p y) = 0 := by
    linarith only [hP]
  have hzero := (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hlen.ne')
  exact ⟨hs', fun a ha => sub_eq_zero.mp ((hp' a ha).trans hzero)⟩

private theorem family_coordinates {l : ConvenienceRate (I → ℝ)} {family : ReversibleFamily}
    {s p : List (Option I)} {x y : I → ℝ} (hf : l.HasFamilyTerms family s p)
    (q : (I → ℝ) →ₗ[ℝ] ℝ) (hq : q = l.substrate ∨ q = l.product)
    (hflat : ∀ t, ((l.term t).2 - q) x = ((l.term t).2 - q) y) :
    ∀ a, a ∈ s ∨ a ∈ p → reactantCoordinate a x = reactantCoordinate a y := by
  obtain ⟨hs, hp, _, hterms⟩ := hf
  have diff (L : (I → ℝ) →ₗ[ℝ] ℝ) (hL : ∃ t, (l.term t).2 = L) :
      L x - L y = q x - q y := by
    obtain ⟨t, rfl⟩ := hL
    have h := hflat t
    simp only [LinearMap.sub_apply] at h
    linarith
  have anchored (h0 : ∃ t, (l.term t).2 = 0) (L : (I → ℝ) →ₗ[ℝ] ℝ)
      (hL : ∃ t, (l.term t).2 = L) : L x = L y := by
    have hzero := diff 0 h0
    simp only [LinearMap.zero_apply, sub_self] at hzero
    linarith [diff L hL]
  have prefixCase (h₁ : ∀ n, ∃ t, (l.term t).2 = reactantExponent (s.take n))
      (h₂ : ∀ n, ∃ t, (l.term t).2 = reactantExponent (p.reverse.take n)) :
      ∀ a, a ∈ s ∨ a ∈ p → reactantCoordinate a x = reactantCoordinate a y := by
    have h0 : ∃ t, (l.term t).2 = 0 := h₁ 0
    rintro a (ha | ha)
    · exact eq_coords_of_prefix s (fun n => anchored h0 _ (h₁ n)) a ha
    · exact eq_coords_of_prefix p.reverse (fun n => anchored h0 _ (h₂ n)) a
        (List.mem_reverse.mpr ha)
  cases family with
  | michaelisMenten =>
    obtain ⟨a, b, rfl, rfl, h0, ha, hb⟩ := hterms
    rintro i (hi | hi)
    · obtain rfl := List.mem_singleton.mp hi
      exact anchored h0 _ ha
    · obtain rfl := List.mem_singleton.mp hi
      exact anchored h0 _ hb
  | ordered => exact prefixCase hterms.1 hterms.2
  | thorellChance => exact prefixCase hterms.1 hterms.2
  | rapidEquilibriumRandom =>
    obtain ⟨h₁, h₂⟩ := hterms
    have h0 : ∃ t, (l.term t).2 = 0 := h₁ [] (List.nil_sublist s)
    rintro a (ha | ha)
    · simpa [reactantExponent] using anchored h0 _ (h₁ [a] (List.singleton_sublist.mpr ha))
    · simpa [reactantExponent] using anchored h0 _ (h₂ [a] (List.singleton_sublist.mpr ha))
  | pingPong =>
    obtain ⟨hs₂, hlen, hleft, hright⟩ := hterms
    rcases hq with rfl | rfl
    · rw [hs] at diff
      obtain ⟨h₁, h₂⟩ := ping_coordinates s p (hlen ▸ hs₂)
        (fun a ha => diff _ (hleft a ha)) (fun a ha => diff _ (hright a ha))
      exact fun a ha => ha.elim (h₁ a) (h₂ a)
    · rw [hp] at diff
      obtain ⟨h₂, h₁⟩ := ping_coordinates p s hs₂
        (fun a ha => diff _ (hright a ha)) (fun a ha => diff _ (hleft a ha))
      exact fun a ha => ha.elim (h₁ a) (h₂ a)

/-- **Strict log-concentration convexity for the five reversible mechanisms.** In a finite
reaction network let every used reaction have the positive denominator terms of reversible
Michaelis–Menten, ordered, rapid-equilibrium random, Thorell–Chance or ping-pong kinetics, with
full substrate and product monomials as numerator exponents and positive equilibrium coefficient.
Each internal coordinate must occur as a substrate or product of at least one used reaction;
external slots are fixed. Then `∑ⱼ Vⱼ/fⱼ(exp y)` is strictly convex on the compatible log
domain, including for signed fluxes and arbitrary additional positive denominator terms. No
rank or exponent-separation hypothesis is needed. For ping-pong the two equal arities are at
least two; the reversible uni-uni case uses the Michaelis–Menten signature.
Sources: Planqué et al., https://doi.org/10.1371/journal.pcbi.1006412, S1 Text, pp. 1–9,
Theorem 1, Lemmas 2–3 and “Rapid Equilibrium Random Mechanism”. -/
theorem strictConvexOn_enzymeCost_reversibleFamilies (A : R → ConvenienceRate (I → ℝ)) (V : R → ℝ)
    (family : R → ReversibleFamily) (s p : R → List (Option I))
    (hshape : ∀ j, V j ≠ 0 → (A j).HasFamilyTerms (family j) (s j) (p j))
    (hcover : ∀ i : I, ∃ j, V j ≠ 0 ∧ (some i ∈ s j ∨ some i ∈ p j)) :
    StrictConvexOn ℝ {y | Compatible (fun j => (A j).rateAtLog y) V}
      (fun y => enzymeCost (fun j => (A j).rateAtLog y) V) := by
  classical
  change StrictConvexOn ℝ (domain A V) _
  by_cases hne : (domain A V).Nonempty
  · obtain ⟨z, hz⟩ := hne
    obtain ⟨A', heq, hor, hside⟩ := exists_orientation A V hz
    suffices StrictConvexOn ℝ (domain A' V) (fun y => enzymeCost (fun j => (A' j).rateAtLog y) V) by
      simpa only [domain, heq] using this
    apply strictConvexOn_enzymeCost_convenience A' V hor
    intro x _ y _ hxy
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
    obtain ⟨j, hj, hc⟩ := hcover i
    have witness (q : (I → ℝ) →ₗ[ℝ] ℝ) (hq : q = (A j).substrate ∨ q = (A j).product) :
        ∃ t, (((A j).term t).2 - q) x ≠ (((A j).term t).2 - q) y := by
      by_contra! hflat
      exact hi (family_coordinates (hshape j hj) q hq hflat (some i) hc)
    refine ⟨j, hj, ?_⟩
    rcases hside j with h | h
    · rw [h]
      obtain ⟨t, ht⟩ := witness _ (Or.inl rfl)
      exact ⟨t, 0, by simp, by simpa using ht⟩
    · rw [h]
      obtain ⟨t, ht⟩ := witness _ (Or.inr rfl)
      exact ⟨t, 0, by simp, by simpa [reverseLaw] using ht⟩
  · rw [Set.not_nonempty_iff_eq_empty.mp hne]
    exact ⟨convex_empty, by simp⟩

end Mechanisms

end MetabolicNetwork.SpecificFlux
