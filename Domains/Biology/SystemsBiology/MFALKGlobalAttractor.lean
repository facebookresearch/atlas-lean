/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.RectangularInvariant
import MathlibExt.Analysis.Convex.BrouwerFixedPoint
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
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
    ((r.smooth_field.locallyLipschitz (by norm_num)).locallyLipschitzOn)
  exact MathlibExt.Analysis.ODE.exists_forward_solution_in_Icc zero_le_one hK r.inward 0 ha

/-- **Cube invariance.** For nonnegative rates, every solution of the MFALK on a closed time
interval `[s,t]` whose state at `s` lies in the closed unit cube stays there throughout `[s,t]`.

Sources: Zarai, Margaliot and Tuller (2017), doi:10.1371/journal.pone.0182178, §2.1. -/
theorem mapsTo_cube (r : Rates n) {s t : ℝ} {x : ℝ → Fin n → ℝ}
    (hx : IsIntegralCurveOn x (fun _ => r.field) (Icc s t)) (hs : x s ∈ Icc 0 1) :
    MapsTo x (Icc s t) (Icc 0 1) :=
  MathlibExt.Analysis.ODE.mapsTo_Icc_of_inward zero_le_one
    (r.smooth_field.locallyLipschitz (by norm_num)) r.inward hx hs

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

end Rates
end MFALK
