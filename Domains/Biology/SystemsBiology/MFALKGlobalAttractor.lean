/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RectangularInvariant
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import MathlibExt.Analysis.ODE.WeightedColumnDecay
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Mean-field exclusion with Langmuir kinetics

Sites are numbered from zero in the code. Bond `0` is the left reservoir and bond `n` the
right reservoir. The boundary exchange rates belong to the environment terms, not to bonds
between occupied sites.
-/

@[expose] public section

open Set
open scoped BigOperators NNReal

noncomputable section

open Filter Topology

namespace MFALK

/-- **Chain rates.** For `n` sites, each of the `n+1` bonds has nonnegative forward and
backward rates, and each site has nonnegative attachment and detachment rates.

Sources: Zarai, Margaliot and Tuller, PLoS ONE 12 (2017), doi:10.1371/journal.pone.0182178,
§1, Eq. (1). -/
structure Rates (n : ℕ) where
  /-- Forward rates `λ` on the two reservoir bonds and all internal bonds, each nonnegative.
Sources: Zarai, Margaliot and Tuller (2017), §1, Eq. (1). -/
  forward : Fin (n + 1) → ℝ≥0
  /-- Backward rates `γ` on the two reservoir bonds and all internal bonds, each nonnegative.
Sources: Zarai, Margaliot and Tuller (2017), §1, Eq. (1). -/
  backward : Fin (n + 1) → ℝ≥0
  /-- Attachment rate `β` from the environment at each site, nonnegative.
Sources: Zarai, Margaliot and Tuller (2017), §1, Eq. (1). -/
  attach : Fin n → ℝ≥0
  /-- Detachment rate `α` to the environment at each site, nonnegative.
Sources: Zarai, Margaliot and Tuller (2017), §1, Eq. (1). -/
  detach : Fin n → ℝ≥0

namespace Rates

variable {n : ℕ}

/-- **Environmental supply at a site.** With nonnegative rates this is attachment, plus entry
from the left reservoir at the first site and from the right reservoir at the last.
Sources: Zarai, Margaliot and Tuller (2017), Eqs. (1)–(2). -/
def supply (r : Rates n) (i : Fin n) : ℝ :=
  (r.attach i : ℝ) + (if i.val = 0 then (r.forward i.castSucc : ℝ) else 0) +
    (if i.val + 1 = n then (r.backward i.succ : ℝ) else 0)

/-- **Environmental loss at a site.** With nonnegative rates this is detachment, plus backward
exit at the first site and forward exit at the last.
Sources: Zarai, Margaliot and Tuller (2017), Eqs. (1)–(2). -/
def loss (r : Rates n) (i : Fin n) : ℝ :=
  (r.detach i : ℝ) + (if i.val = 0 then (r.backward i.castSucc : ℝ) else 0) +
    (if i.val + 1 = n then (r.forward i.succ : ℝ) else 0)

/-- **Internal directed hopping rate.** For nonnegative rates a hop to the next site has its
bond's forward rate, a hop to the preceding site its backward rate, and any other hop rate zero.
Sources: Zarai, Margaliot and Tuller (2017), Eq. (1). -/
def hop (r : Rates n) (i j : Fin n) : ℝ :=
  if i.val + 1 = j.val then (r.forward i.succ : ℝ)
  else if j.val + 1 = i.val then (r.backward i.castSucc : ℝ) else 0

/-- **Entry rate per vacancy.** For nonnegative rates the environmental supply plus the sum of
incoming hop rates times their source occupancies is the entry rate per vacancy at a site.
Sources: Zarai, Margaliot and Tuller (2017), Eq. (1). -/
def inflow (r : Rates n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.supply i + ∑ j, r.hop j i * x j

/-- **Exit rate per occupant.** For nonnegative rates the environmental loss plus the sum of
outgoing hop rates times the target vacancies is the exit rate per occupant at a site.
Sources: Zarai, Margaliot and Tuller (2017), Eq. (1). -/
def outflow (r : Rates n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  r.loss i + ∑ j, r.hop i j * (1 - x j)

/-- **MFALK vector field.** For nonnegative rates and occupancies `x` the derivative at a
site `i` is `(1 − xᵢ)(bᵢ + ∑ⱼ kⱼᵢ xⱼ) − xᵢ(dᵢ + ∑ⱼ kᵢⱼ(1 − xⱼ))`, where internal hops `k` are
zero except for forward and backward nearest neighbors. The site supply `bᵢ` is attachment plus
left forward and right backward reservoir entry at the corresponding ends; the site loss `dᵢ`
is detachment plus left backward and right forward exit. The polynomial is defined also off the
physical cube; when there is only one site, both reservoirs act there.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eqs. (1), (11)–(12).
-/
def field (r : Rates n) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  (1 - x i) * r.inflow x i - x i * r.outflow x i

/-- **Right-end output.** On a nonempty chain of `m+1` sites with nonnegative rates and state
`x`, the net output is `(λ + α)x − (γ + β)(1 − x)` using the last site's occupancy, detachment
and attachment and the right reservoir's forward and backward rates.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Eq. (3). -/
def output {m : ℕ} (r : Rates (m + 1)) (x : Fin (m + 1) → ℝ) : ℝ :=
  ((r.forward (Fin.last (m + 1)) : ℝ) + r.detach (Fin.last m)) * x (Fin.last m) -
    ((r.backward (Fin.last (m + 1)) : ℝ) + r.attach (Fin.last m)) * (1 - x (Fin.last m))

private theorem hop_nonneg (r : Rates n) (i j : Fin n) : 0 ≤ r.hop i j := by
  unfold hop
  split_ifs <;> positivity

private theorem supply_nonneg (r : Rates n) (i : Fin n) : 0 ≤ r.supply i := by
  unfold supply
  split_ifs <;> positivity

private theorem loss_nonneg (r : Rates n) (i : Fin n) : 0 ≤ r.loss i := by
  unfold loss
  split_ifs <;> positivity

private theorem flow_nonneg (r : Rates n) {x : Fin n → ℝ} (hx : x ∈ Icc 0 1) (i : Fin n) :
    0 ≤ r.inflow x i ∧ 0 ≤ r.outflow x i := by
  exact ⟨add_nonneg (r.supply_nonneg _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (r.hop_nonneg _ _) (hx.1 j)),
    add_nonneg (r.loss_nonneg _) (Finset.sum_nonneg fun j _ =>
    mul_nonneg (r.hop_nonneg _ _) (sub_nonneg.mpr (hx.2 j)))⟩

private theorem smooth_field (r : Rates n) : ContDiff ℝ 1 r.field := by
  apply contDiff_pi.2
  intro i
  unfold field inflow outflow
  fun_prop

private theorem inward (r : Rates n) (x : Fin n → ℝ) (hx : x ∈ Icc 0 1) (i : Fin n) :
    (x i = 0 → 0 ≤ r.field x i) ∧ (x i = 1 → r.field x i ≤ 0) := by
  obtain ⟨ha, hb⟩ := r.flow_nonneg hx i
  constructor <;> intro hi <;> simp [field, hi, ha, hb]

/-- **Existence in the unit cube.** For nonnegative chain rates, from every initial occupancy in
`[0,1]ⁿ` there is a solution of the MFALK equations for all nonnegative times that stays in the
cube, including at time zero.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §§1, 2.1. -/
theorem exists_solution (r : Rates n) {a : Fin n → ℝ} (ha : a ∈ Icc 0 1) :
    ∃ x : ℝ → Fin n → ℝ, x 0 = a ∧ (∀ t ∈ Ici 0, x t ∈ Icc 0 1) ∧
      ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t := by
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact
    (isCompact_Icc : IsCompact (Icc (0 : Fin n → ℝ) 1))
    ((r.smooth_field.locallyLipschitz).locallyLipschitzOn)
  exact MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc zero_le_one hK r.inward 0 ha

/-- **Cube invariance.** For nonnegative rates, every solution of the MFALK on a closed time
interval `[s,t]` whose state at `s` lies in the closed unit cube stays there throughout `[s,t]`.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §2.1. -/
theorem mapsTo_cube (r : Rates n) {s t : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => r.field) (Icc s t)) (hs : x s ∈ Icc 0 1) :
    MapsTo x (Icc s t) (Icc 0 1) :=
  MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward zero_le_one
    (r.smooth_field.locallyLipschitz) r.inward hx hs

/-- **A steady state in the closed cube.** For any nonnegative chain rates, there is an
occupancy vector in `[0,1]ⁿ` at which every component of the MFALK field vanishes. This does
not assert interiority or uniqueness without hypotheses on the rates.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §2.3;
the normalized fixed-point map used in the proof is derived here. -/
theorem exists_steadyState (r : Rates n) : ∃ e ∈ Icc (0 : Fin n → ℝ) 1, r.field e = 0 := by
  let T (x : Fin n → ℝ) (i : Fin n) := (x i + r.inflow x i) / (1 + r.inflow x i + r.outflow x i)
  have hd {x : Fin n → ℝ} (hx : x ∈ Icc 0 1) (i : Fin n) :
      0 < 1 + r.inflow x i + r.outflow x i := by linarith [(r.flow_nonneg hx i).1,
        (r.flow_nonneg hx i).2]
  have hT : ContinuousOn T (Icc 0 1) := by
    apply continuousOn_pi.2
    intro i
    apply ContinuousOn.div
    · unfold inflow
      fun_prop
    · unfold inflow outflow
      fun_prop
    · exact fun x hx => (hd hx i).ne'
  have hbox : MapsTo T (Icc 0 1) (Icc 0 1) := by
    intro x hx
    constructor <;> intro i
    · exact div_nonneg (add_nonneg (hx.1 i) (r.flow_nonneg hx i).1) (hd hx i).le
    · apply (div_le_one (hd hx i)).2
      linarith [(show x i ≤ 1 from hx.2 i), (r.flow_nonneg hx i).2]
  obtain ⟨e, he, h⟩ := MathlibExt.Analysis.Convex.BrouwerFixedPoint.exists_fixedPoint
    isCompact_Icc (convex_Icc _ _) (nonempty_Icc.mpr zero_le_one) hT hbox
  refine ⟨e, he, funext fun i => ?_⟩
  have hfix : (e i + r.inflow e i) / (1 + r.inflow e i + r.outflow e i) = e i :=
    congrFun h i
  have hmul := (div_eq_iff (hd he i).ne').mp hfix
  change (1 - e i) * r.inflow e i - e i * r.outflow e i = 0
  linarith only [hmul]

private def transfer (r : Rates n) (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  r.hop j i * (1 - (x i + y i) / 2) + r.hop i j * ((x i + y i) / 2)

private def secant (r : Rates n) (x y : Fin n → ℝ) (i j : Fin n) : ℝ :=
  r.transfer x y i j - if i = j then r.supply i + r.loss i + ∑ k, r.transfer x y k i else 0

private theorem transfer_nonneg (r : Rates n) {x y : Fin n → ℝ}
    (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1) (i j : Fin n) : 0 ≤ r.transfer x y i j := by
  have hxi : x i ≤ 1 := hx.2 i
  have hyi : y i ≤ 1 := hy.2 i
  exact add_nonneg (mul_nonneg (r.hop_nonneg _ _) (by linarith))
    (mul_nonneg (r.hop_nonneg _ _) (by
      linarith [show 0 ≤ x i from hx.1 i, show 0 ≤ y i from hy.1 i]))

private theorem secant_apply (r : Rates n) (x y : Fin n → ℝ) (i : Fin n) :
    r.field x i - r.field y i = ∑ j, r.secant x y i j * (x j - y j) := by
  let H (v : Fin n → ℝ) (j : Fin n) := (1 - v i) * (r.hop j i * v j) -
    v i * (r.hop i j * (1 - v j))
  have hf (v : Fin n → ℝ) : r.field v i = (1 - v i) * r.supply i - v i * r.loss i + ∑ j, H v j := by
    simp only [field, inflow, outflow, H, Finset.sum_sub_distrib, mul_add, Finset.mul_sum]
    ring
  have hpair (j) : H x j - H y j =
      r.transfer x y i j * (x j - y j) - r.transfer x y j i * (x i - y i) := by
    dsimp [H, transfer]; ring
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun j _ => hpair j)
  simp only [Finset.sum_sub_distrib, ← Finset.sum_mul] at hsum
  rw [hf, hf]
  simp only [secant, sub_mul, Finset.sum_sub_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  linarith only [hsum]

private theorem secant_column (r : Rates n) (x y w : Fin n → ℝ) (j : Fin n) :
    (∑ i, w i * r.secant x y i j) =
      (∑ i, (w i - w j) * r.transfer x y i j) - w j * (r.supply j + r.loss j) := by
  simp only [secant, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, sub_mul, Finset.sum_sub_distrib,
    mul_add, Finset.mul_sum]
  ring

private theorem cube_at (r : Rates n) {x : ℝ → Fin n → ℝ}
    (hx : ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t) (ha : x 0 ∈ Icc 0 1)
    {t : ℝ} (ht : 0 ≤ t) : x t ∈ Icc 0 1 :=
  r.mapsTo_cube (s := 0) (t := t) (fun u hu => (hx u hu.1).hasDerivWithinAt) ha ⟨ht, le_rfl⟩

private theorem weighted_estimate (r : Rates n) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {s t k : ℝ} (hst : s ≤ t) {x y : ℝ → Fin n → ℝ}
    (hx : ∀ u ∈ Icc s t, HasDerivAt x (r.field (x u)) u)
    (hy : ∀ u ∈ Icc s t, HasDerivAt y (r.field (y u)) u)
    (hxC : ∀ u ∈ Icc s t, x u ∈ Icc 0 1) (hyC : ∀ u ∈ Icc s t, y u ∈ Icc 0 1)
    (hcol : ∀ u ∈ Icc s t, ∀ j, (∑ i, (w i - w j) * r.transfer (x u) (y u) i j) -
      w j * (r.supply j + r.loss j) ≤ k * w j) :
    (∑ i, w i * |x t i - y t i|) ≤ Real.exp (k * (t - s)) * ∑ i, w i * |x s i - y s i| := by
  apply MathlibExt.Analysis.ODE.weighted_l1_le_exp_of_column_sum hst hw
    (A := fun u => r.secant (x u) (y u)) (z := fun u i => x u i - y u i)
  · intro u hu i
    rw [← r.secant_apply]
    exact (hasDerivAt_pi.mp (hx u hu) i).sub (hasDerivAt_pi.mp (hy u hu) i)
  · intro u hu i j hij
    simpa [secant, hij] using r.transfer_nonneg (hxC u hu) (hyC u hu) i j
  · intro u hu j
    rw [r.secant_column]
    exact hcol u hu j

/-- **ℓ¹ contraction rate.** For a nonempty chain of `m+1` sites with nonnegative rates, `η` is
the largest of the negatives of the total environmental exchange rates at individual sites,
including the reservoir terms at the endpoints. Both ends contribute for a one-site chain.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 2. -/
def eta {m : ℕ} (r : Rates (m + 1)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun j => -(r.supply j + r.loss j))

/-- **ℓ¹ estimate.** For any nonempty chain with nonnegative rates, two solutions of its
MFALK equations on nonnegative times starting in the unit cube have ℓ¹ distance at time `t ≥ 0`
at most `exp(ηt)` times their initial ℓ¹ distance, where `η ≤ 0` is the maximum over the sites of
minus the total environmental exchange rate. No persistence or connectedness is required.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 2. -/
theorem l1_contraction {m : ℕ} (r : Rates (m + 1)) {x y : ℝ → Fin (m + 1) → ℝ}
    (hx : ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t)
    (hy : ∀ t ∈ Ici 0, HasDerivAt y (r.field (y t)) t)
    (ha : x 0 ∈ Icc 0 1) (hb : y 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 ≤ t) :
    r.eta ≤ 0 ∧ (∑ i, |x t i - y t i|) ≤ Real.exp (r.eta * t) * ∑ i, |x 0 i - y 0 i| := by
  constructor
  · exact (Finset.sup'_le_iff _ _).mpr fun i _ => neg_nonpos.mpr (add_nonneg (r.supply_nonneg i)
      (r.loss_nonneg i))
  · have h := r.weighted_estimate (w := fun _ => 1) (fun _ => zero_lt_one) (k := r.eta) ht
      (fun u hu => hx u hu.1) (fun u hu => hy u hu.1)
      (fun _ hu => r.cube_at hx ha hu.1) (fun _ hu => r.cube_at hy hb hu.1) (by
        intro u hu j
        simpa only [sub_self, zero_mul, Finset.sum_const_zero, one_mul, zero_sub, mul_one, eta]
          using Finset.le_sup' (fun i => -(r.supply i + r.loss i)) (Finset.mem_univ j))
    simpa using h

private def dual (r : Rates n) : Rates n := ⟨r.backward, r.forward, r.detach, r.attach⟩

private theorem dual_hop (r : Rates n) (i j : Fin n) : r.dual.hop i j = r.hop j i := by
  by_cases a : i.val + 1 = j.val
  · have b : j.val + 1 ≠ i.val := by omega
    have e : i.succ = j.castSucc := Fin.ext a
    simp [hop, dual, a, b, e]
  · by_cases b : j.val + 1 = i.val
    · have e : j.succ = i.castSucc := Fin.ext b
      simp [hop, dual, a, b, e]
    · simp [hop, a, b]

private theorem dual_field (r : Rates n) (x : Fin n → ℝ) (i : Fin n) :
    r.dual.field (1 - x) i = -r.field x i := by
  simp only [field, inflow, outflow, Pi.sub_apply, Pi.one_apply, sub_sub_cancel,
    dual_hop, show r.dual.supply i = r.loss i from rfl,
    show r.dual.loss i = r.supply i from rfl]
  ring

private def leftEnabled (r : Rates n) : Prop :=
  (∀ i : Fin n, 0 < (r.forward i.castSucc : ℝ) + r.attach i) ∧ 0 < r.forward (Fin.last n)

private def allForward (r : Rates n) : Prop := ∀ j, 0 < r.forward j

/-- **Two-sided persistence hypothesis.** All rates are nonnegative. Either both
`λᵢ + βᵢ₊₁ > 0` and `γᵢ + αᵢ₊₁ > 0` hold at every bond `0 ≤ i ≤ n`, using zero for the two
site rates at `n+1`, or all forward rates are positive, or all backward rates are positive.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 1,
Eqs. (4)–(6); the two-sided sufficient hypothesis is a correction, not the printed disjunction.
-/
def PersistentRates (r : Rates n) : Prop :=
  (((∀ i : Fin n, 0 < (r.forward i.castSucc : ℝ) + r.attach i) ∧ 0 < r.forward (Fin.last n)) ∧
    ((∀ i : Fin n, 0 < (r.backward i.castSucc : ℝ) + r.detach i) ∧ 0 < r.backward (Fin.last n))) ∨
    (∀ j, 0 < r.forward j) ∨ (∀ j, 0 < r.backward j)

private theorem forward_left (r : Rates n) (h : r.allForward) : r.leftEnabled :=
  ⟨fun i => add_pos_of_pos_of_nonneg (show 0 < (r.forward i.castSucc : ℝ) from h _) (r.attach i).2,
    h _⟩

private theorem persistent_dual (r : Rates n) (h : r.PersistentRates) : r.dual.PersistentRates := by
  rcases h with h | h | h
  · exact Or.inl ⟨h.2, h.1⟩
  · exact Or.inr (Or.inr h)
  · exact Or.inr (Or.inl h)

private theorem interior_test {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ Icc 0 1)
    (hz : ∀ i, x i = 0 → r.field x i = 0) : ∀ i, 0 < x i := by
  have hI (i) (h : x i = 0) : r.inflow x i = 0 := by simpa [field, h] using hz i h
  have hseed (i) (h : 0 < r.supply i) : 0 < x i := by
    by_contra! hneg
    have he := hI i (le_antisymm hneg (hx.1 i))
    have hsum := Finset.sum_nonneg (s := Finset.univ) (fun j _ =>
      mul_nonneg (r.hop_nonneg j i) (show 0 ≤ x j from hx.1 j))
    dsimp [inflow] at he
    linarith
  have hmove (i j) (hi : 0 < x i) (hij : 0 < r.hop i j) : 0 < x j := by
    by_contra! hn
    have he := hI j (le_antisymm hn (hx.1 j))
    have hterm := Finset.single_le_sum (f := fun k => r.hop k j * x k)
      (fun k _ => mul_nonneg (r.hop_nonneg _ _) (hx.1 k)) (Finset.mem_univ i)
    dsimp [inflow] at he
    linarith [r.supply_nonneg j, mul_pos hij hi]
  have hatt (i) (h : 0 < (r.attach i : ℝ)) : 0 < x i := by
    apply hseed; unfold supply; split_ifs <;> positivity
  have hleft (h : r.leftEnabled) : ∀ i, 0 < x i := by
    apply Fin.induction
    · apply hseed
      have h0 := h.1 0
      unfold supply
      simp only [Fin.val_zero, ite_true]
      apply add_pos_of_pos_of_nonneg (by linarith only [h0])
      exact ite_nonneg (fun _ => (r.backward _).2) (fun _ => le_rfl)
    · intro j ih
      have ha := h.1 j.succ
      by_cases hb : 0 < (r.attach j.succ : ℝ)
      · exact hatt _ hb
      · apply hmove j.castSucc j.succ ih
        simp only [hop, Fin.val_castSucc, Fin.val_succ, ite_true]
        change 0 < (r.forward j.succ.castSucc : ℝ)
        linarith
  rcases hP with h | h | h
  · exact hleft h.1
  · exact hleft (r.forward_left h)
  · apply Fin.reverseInduction
    · apply hseed
      have he : 0 < (r.backward (Fin.last m).succ : ℝ) := h _
      unfold supply
      simp only [Fin.val_last, ite_true]
      split_ifs <;> positivity
    · intro j ih
      apply hmove j.succ j.castSucc ih
      have hh : j.val + 1 + 1 ≠ j.val := by omega
      simpa [hop, hh] using (show 0 < (r.backward j.succ.castSucc : ℝ) from h _)

private theorem interior_faces {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    {x : Fin (m + 1) → ℝ} (hx : x ∈ Icc 0 1)
    (hz : ∀ i, x i = 0 → r.field x i = 0) (ho : ∀ i, x i = 1 → r.field x i = 0) :
    ∀ i, x i ∈ Ioo (0 : ℝ) 1 := by
  have hv : (1 - x) ∈ Icc (0 : Fin (m + 1) → ℝ) 1 := by
    constructor <;> intro i
    · exact sub_nonneg.mpr (hx.2 i)
    · exact sub_le_self _ (hx.1 i)
  have hu := r.dual.interior_test (r.persistent_dual hP) hv (by
    intro i hi
    have hi' : x i = 1 := by change 1 - x i = 0 at hi; linarith
    rw [r.dual_field, ho i hi', neg_zero])
  exact fun i => ⟨r.interior_test hP hx hz i, sub_pos.mp (hu i)⟩

private theorem interior_at {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates)
    {x : ℝ → Fin (m + 1) → ℝ} (hx : ∀ t ∈ Ici 0, HasDerivAt x (r.field (x t)) t)
    (ha : x 0 ∈ Icc 0 1) {t : ℝ} (ht : 0 < t) : ∀ i, x t i ∈ Ioo (0 : ℝ) 1 := by
  apply r.interior_faces hP (r.cube_at hx ha ht.le)
  · intro i hi
    have hmin : IsLocalMin (fun u => x u i) t := by
      filter_upwards [lt_mem_nhds ht] with u hu
      change x t i ≤ x u i
      rw [hi]
      exact (r.cube_at hx ha (le_of_lt hu)).1 i
    exact hmin.hasDerivAt_eq_zero (hasDerivAt_pi.mp (hx t ht.le) i)
  · intro i hi
    have hmax : IsLocalMax (fun u => x u i) t := by
      filter_upwards [lt_mem_nhds ht] with u hu
      change x u i ≤ x t i
      rw [hi]
      exact (r.cube_at hx ha (le_of_lt hu)).2 i
    exact hmax.hasDerivAt_eq_zero (hasDerivAt_pi.mp (hx t ht.le) i)

/-- **Uniform persistence.** For a nonempty MFALK chain with nonnegative rates satisfying the
two-sided persistence hypothesis (or all forward rates positive, or all backward rates positive),
after every positive time `τ` there is a common `0 < d ≤ 1/2` such that every occupancy of every
solution starting in the cube belongs to `[d,1−d]` at every time `t+τ` for `t ≥ 0`.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, Proposition 1;
proved here under the corrected rate hypothesis. -/
theorem persistence {m : ℕ} (r : Rates (m + 1)) (hP : r.PersistentRates) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d ∈ Ioc (0 : ℝ) (1 / 2), ∀ x : ℝ → Fin (m + 1) → ℝ,
      (∀ u ∈ Ici 0, HasDerivAt x (r.field (x u)) u) → x 0 ∈ Icc 0 1 →
      ∀ t ∈ Ici 0, ∀ i, x (t + τ) i ∈ Icc d (1 - d) := by
  let C := Icc (0 : Fin (m + 1) → ℝ) 1
  choose X h0 hC hODE using fun a : C => r.exists_solution a.property
  have hlip (i) : Continuous (fun a : C => X a τ i) := by
    apply LipschitzWith.continuous (K := (Fintype.card (Fin (m + 1)) : ℝ≥0))
    apply LipschitzWith.of_dist_le_mul
    intro a b
    have h := r.l1_contraction (hODE a) (hODE b) (hC a 0 le_rfl) (hC b 0 le_rfl) hτ.le
    have h₁ : Real.exp (r.eta * τ) ≤ 1 := Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg h.1 hτ.le)
    calc dist (X a τ i) (X b τ i) = |X a τ i - X b τ i| := Real.dist_eq _ _
      _ ≤ ∑ j, |X a τ j - X b τ j| := Finset.single_le_sum
        (fun j _ => abs_nonneg (X a τ j - X b τ j)) (Finset.mem_univ i)
      _ ≤ ∑ j, |X a 0 j - X b 0 j| := h.2.trans (mul_le_of_le_one_left (by positivity) h₁)
      _ ≤ ∑ _j : Fin (m + 1), dist a b := Finset.sum_le_sum fun j _ => by
        rw [h0 a, h0 b, ← Real.dist_eq]; exact dist_le_pi_dist a.val b.val j
      _ = _ := by simp
  have hi (i) := (isCompact_univ : IsCompact (univ : Set C)).exists_forall_le'
    (a := (0 : ℝ)) (f := fun a : C => min (X a τ i) (1 - X a τ i))
    ((hlip i).min (continuous_const.sub (hlip i))).continuousOn (by
      intro a _
      obtain ⟨hu, hv⟩ := r.interior_at hP (hODE a) (hC a 0 le_rfl) hτ i
      exact lt_min hu (sub_pos.mpr hv))
  choose d hd hd' using hi
  let d₀ := Finset.univ.inf' Finset.univ_nonempty d
  refine ⟨min (1 / 2) d₀, ⟨lt_min (by norm_num) ((Finset.lt_inf'_iff _).mpr fun j _ => hd j),
    min_le_left _ _⟩, ?_⟩
  intro x hx ha t ht i
  let b : C := ⟨x t, r.cube_at hx ha ht⟩
  let y (u : ℝ) := x (t + u)
  have hy (u : ℝ) (hu : 0 ≤ u) : HasDerivAt y (r.field (y u)) u := by
    simpa [y] using (hx (t + u) (add_nonneg ht hu)).scomp u ((hasDerivAt_id u).const_add t)
  have hy₀ : y 0 = b := by simp [y, b]
  have h := (r.l1_contraction hy (hODE b) (by rw [hy₀]; exact b.property) (hC b 0 le_rfl) hτ.le).2
  rw [hy₀, h0 b] at h
  simp only [sub_self, abs_zero, Finset.sum_const_zero, mul_zero] at h
  have heq := (Finset.single_le_sum (f := fun j => |y τ j - X b τ j|)
    (fun j _ => abs_nonneg _) (Finset.mem_univ i)).trans h
  have hei : y τ i = X b τ i := sub_eq_zero.mp (abs_nonpos_iff.mp heq)
  change y τ i ∈ _
  rw [hei]
  have hd₀ : min (1 / 2) d₀ ≤ d i := (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ i))
  have hdᵢ := le_min_iff.mp (hd' i b (mem_univ _))
  exact ⟨hd₀.trans hdᵢ.1, by linarith [hdᵢ.2]⟩

end Rates
end MFALK
