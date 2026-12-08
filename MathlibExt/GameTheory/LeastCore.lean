/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Order.Filter.Extr
public import MathlibExt.GameTheory.BondarevaShapley
public import MathlibExt.GameTheory.Nucleolus
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Order.Lattice
import Mathlib.Tactic

/-!
# The least core of a transferable-utility game

On a finite set of at least two players, the largest excess of an efficient payoff vector is
the largest excess, worth minus total payoff, of a proper nonempty coalition. The least core
consists of the efficient payoff vectors that minimize it, and the least-core value is the
minimum.

## Main definitions

* `largestExcess v hcard x`: the largest excess of a proper nonempty coalition at `x`.
* `leastCore v hcard`: the efficient payoff vectors minimizing `largestExcess v hcard`.
* `leastCoreValue v hcard`: the minimum of `largestExcess v hcard` over the efficient payoff
  vectors.

## Main results

* `exists_isMinOn_largestExcess`: the minimum is attained, so the least core is nonempty.
* `leastCore_linearProgram`: the least-core value is the optimal value of the least-core linear
  program, whose optimal payoff vectors are the least core; the strong `t`-core is nonempty
  exactly when `t` is at least the least-core value; and the core is nonempty exactly when the
  least-core value is at most `0`.

The declarations keep the names under which `WantedExt` stated `largestExcess` and `leastCore`.

## References

* M. Benedek, J. Fliege and T.-D. Nguyen, *Finding and verifying the nucleolus of cooperative
  games*, Mathematical Programming 190 (2021), 135–170, Sections 1 and 2.1 (the published
  version, open access, the version read).
* C. Li and V. Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under
  Noise*, AAAI 2015, 979–985, Definition 1 (the published version, open access, the version
  read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.LeastCoreWanted

open Finset ShapleyValue Nucleolus

variable {Player : Type*} [Fintype Player] [DecidableEq Player]

/-- The largest excess among proper nonempty coalitions. The cardinality bound ensures
that the maximum is over a nonempty family.

Source: M. Benedek, J. Fliege and T.-D. Nguyen, *Finding and verifying the nucleolus of
cooperative games*, Mathematical Programming 190 (2021), 135–170, Sections 1 and 2.1, the
excess and the worst dissatisfaction (the published version, open access, the version read). -/
noncomputable def largestExcess (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player)
    (x : Player → ℝ) : ℝ :=
  (properCoalitions (Player := Player)).sup' (by
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (Nat.lt_of_succ_le hcard)
    refine ⟨{i}, (mem_properCoalitions {i}).mpr ⟨Finset.singleton_nonempty i, ?_⟩⟩
    intro h
    have hj : j ∈ ({i} : Finset Player) := h.symm ▸ Finset.mem_univ j
    exact hij (Finset.mem_singleton.mp hj).symm) (excess v x)

/-- **Least core of a transferable-utility game.** On a finite player type with at least
two players, the least core consists exactly of the efficient payoff vectors minimizing
the largest proper nonempty coalition excess over all efficient payoff vectors.
Efficiency means that the total payoff equals the worth of the grand coalition, and
coalition excess is worth minus the sum of its members' payoffs. Individual rationality
is not required. Neither the empty nor grand coalition enters the maximum, and the
maximum may be negative.

Sources: Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative
games*, §§1 and 2.1, pp. 136, 138, https://doi.org/10.1007/s10107-020-01527-9;
Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*,
Definition 1, pp. 979–980, https://doi.org/10.1609/aaai.v29i1.9300. -/
def leastCore (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player) :
    {C : Set (Player → ℝ) // ∀ x : Player → ℝ,
      x ∈ C ↔ x ∈ preimputations v ∧
        ∀ y : Player → ℝ, y ∈ preimputations v →
          largestExcess v hcard x ≤ largestExcess v hcard y} :=
  ⟨{x | x ∈ preimputations v ∧ ∀ y : Player → ℝ, y ∈ preimputations v →
      largestExcess v hcard x ≤ largestExcess v hcard y}, fun _ => Iff.rfl⟩

/-- **Least-core value.** Let $v$ be a normalized transferable-utility game on a finite set $N$
of at least two players, and for an efficient payoff vector $x$, one with
$\sum_{i \in N} x_i = v(N)$, let $\mu_v(x)$ be the largest excess
$v(S) - \sum_{i \in S} x_i$ of a proper nonempty coalition $S$. The least-core value
$\varepsilon_0(v)$ is the infimum of $\mu_v(x)$ over the efficient payoff vectors $x$; by
`exists_isMinOn_largestExcess` it is attained, so it is their minimum.

Source: introduced here, for the smallest $\varepsilon^*$ for which the set of efficient payoff
vectors at which every proper nonempty coalition has excess at most $\varepsilon^*$ is nonempty,
of M. Benedek, J. Fliege and T.-D. Nguyen, *Finding and verifying the nucleolus of cooperative
games*, Mathematical Programming 190 (2021), 135–170, Section 2.1, and the minimum $\varepsilon$
of C. Li and V. Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under
Noise*, AAAI 2015, Definition 1 (the published versions, open access, the versions read), which
are defined there as the smallest slack with a nonempty relaxed core; `leastCore_linearProgram`
shows that the two agree. -/
noncomputable def leastCoreValue (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player) : ℝ :=
  sInf (largestExcess v hcard '' preimputations v)

/-! ### The largest excess -/

-- A payoff vector meets every proper nonempty coalition's constraint with slack `t` exactly when
-- its largest excess is at most `t`.
private theorem forall_le_sum_add_iff (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player)
    (x : Player → ℝ) (t : ℝ) :
    (∀ S ∈ properCoalitions, v.charFun (S : Set Player) ≤ ∑ i ∈ S, x i + t) ↔
      largestExcess v hcard x ≤ t := by
  unfold largestExcess
  rw [sup'_le_iff]
  refine forall₂_congr fun S _ => ?_
  unfold excess
  constructor <;> intro h <;> linarith

-- The largest excess is continuous in the payoff vector.
private theorem continuous_largestExcess (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player) :
    Continuous (largestExcess v hcard) := by
  unfold largestExcess
  refine Continuous.finset_sup'_apply _ fun S _ => ?_
  unfold excess
  exact continuous_const.sub (continuous_finsetSum _ fun i _ => continuous_apply i)

-- Each singleton is a proper nonempty coalition, so its excess is at most the largest excess.
private theorem excess_singleton_le (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player)
    (x : Player → ℝ) (i : Player) :
    v.charFun {i} - x i ≤ largestExcess v hcard x := by
  have hmem : ({i} : Finset Player) ∈ properCoalitions := by
    obtain ⟨a, b, hab⟩ := Fintype.exists_pair_of_one_lt_card (Nat.lt_of_succ_le hcard)
    refine (mem_properCoalitions {i}).mpr ⟨singleton_nonempty i, fun h => ?_⟩
    have ha : a ∈ ({i} : Finset Player) := h.symm ▸ mem_univ a
    have hb : b ∈ ({i} : Finset Player) := h.symm ▸ mem_univ b
    exact hab ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
  have h := le_sup' (excess v x) hmem
  unfold excess at h
  rw [coe_singleton, sum_singleton] at h
  exact h

/-! ### The minimum is attained -/

/-- **The least-core value is attained.** Let $v$ be a normalized transferable-utility game on a
finite set $N$ of at least two players. For an efficient payoff vector $x$, one with
$\sum_{i \in N} x_i = v(N)$, let $\mu_v(x)$ be the largest excess $v(S) - \sum_{i \in S} x_i$
of a proper nonempty coalition $S$. Then:
1. some efficient $x^*$ has $\mu_v(x^*) \le \mu_v(y)$ for every efficient $y$;
2. hence the least core, the set of such $x^*$, is nonempty;
3. and the least-core value $\varepsilon_0(v)$, the infimum of $\mu_v$ over the efficient
   payoff vectors, is its minimum.

Source's version: Benedek, Fliege and Nguyen state that least-core payoff vectors always exist
(Section 1), and define the least core with the smallest slack for which the relaxed core is
nonempty (Section 2.1); Li and Conitzer define the least core as the nonempty relaxed core with
the minimum slack (Definition 1). Derived here: the attainment, by the compactness of the
efficient payoff vectors $x$ with $\mu_v(x) \le \mu_v(x^0)$ for the equal split $x^0$, as the
page sketches.

Source: M. Benedek, J. Fliege and T.-D. Nguyen, *Finding and verifying the nucleolus of
cooperative games*, Mathematical Programming 190 (2021), 135–170, Sections 1 and 2.1 (the
published version, open access, the version read); C. Li and V. Conitzer, *Cooperative Game
Solution Concepts That Maximize Stability under Noise*, AAAI 2015, Definition 1 (the published
version, open access, the version read). -/
theorem exists_isMinOn_largestExcess (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player) :
    (∃ x ∈ preimputations v, IsMinOn (largestExcess v hcard) (preimputations v) x) ∧
      (leastCore v hcard).1.Nonempty ∧
      IsLeast (largestExcess v hcard '' preimputations v) (leastCoreValue v hcard) := by
  set μ := largestExcess v hcard with hμ
  have hcont : Continuous μ := continuous_largestExcess v hcard
  have hn : (Fintype.card Player : ℝ) ≠ 0 := by
    have : 0 < Fintype.card Player := by omega
    exact_mod_cast this.ne'
  -- the equal split
  let x0 : Player → ℝ := fun _ => v.charFun Set.univ / Fintype.card Player
  have hx0 : x0 ∈ preimputations v := by
    change ∑ i, x0 i = v.charFun Set.univ
    simp only [x0, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  set c := μ x0
  -- the efficient sublevel set of `x0`
  let K : Set (Player → ℝ) := {x | ∑ i, x i = v.charFun Set.univ} ∩ {x | μ x ≤ c}
  have hKclosed : IsClosed K :=
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const).inter
      (isClosed_le hcont continuous_const)
  let lo : Player → ℝ := fun i => v.charFun {i} - c
  let hi : Player → ℝ := fun i => v.charFun Set.univ - ∑ j ∈ univ.erase i, lo j
  have hKsub : K ⊆ Set.Icc lo hi := by
    rintro x ⟨hsum, hle⟩
    have hle' : μ x ≤ c := hle
    have hlo : ∀ i, lo i ≤ x i := fun i => by
      have h := excess_singleton_le v hcard x i
      rw [← hμ] at h
      change v.charFun {i} - c ≤ x i
      linarith
    refine ⟨hlo, fun i => ?_⟩
    have hsplit := add_sum_erase univ x (mem_univ i)
    have hrest : ∑ j ∈ univ.erase i, lo j ≤ ∑ j ∈ univ.erase i, x j :=
      sum_le_sum fun j _ => hlo j
    have hsum' : ∑ i, x i = v.charFun Set.univ := hsum
    change x i ≤ v.charFun Set.univ - ∑ j ∈ univ.erase i, lo j
    linarith
  have hKcompact : IsCompact K :=
    Metric.isCompact_iff_isClosed_bounded.mpr ⟨hKclosed, (Metric.isBounded_Icc lo hi).subset hKsub⟩
  have hKne : K.Nonempty := ⟨x0, hx0, show μ x0 ≤ c from le_rfl⟩
  obtain ⟨xs, ⟨hxsPI, hxsc⟩, hmin⟩ := hKcompact.exists_isMinOn hKne hcont.continuousOn
  have hglobal : ∀ y ∈ preimputations v, μ xs ≤ μ y := by
    intro y hy
    rcases le_or_gt (μ y) c with hyc | hyc
    · exact hmin ⟨hy, hyc⟩
    · exact hxsc.trans hyc.le
  have hleast : IsLeast (μ '' preimputations v) (μ xs) :=
    ⟨⟨xs, hxsPI, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hglobal y hy⟩
  refine ⟨⟨xs, hxsPI, fun y hy => hglobal y hy⟩, ⟨xs, ((leastCore v hcard).2 xs).mpr
    ⟨hxsPI, hglobal⟩⟩, ?_⟩
  unfold leastCoreValue
  rw [← hμ, hleast.csInf_eq]
  exact hleast

/-! ### The least-core linear program -/

/-- **Least-core linear program and core feasibility.** Let $v$ be a normalized
transferable-utility game on a finite set $N$ of at least two players, and let
$\varepsilon_0(v)$ be its least-core value, the minimum over the efficient payoff vectors $x$ of
the largest excess $v(S) - \sum_{i \in S} x_i$ of a proper nonempty coalition $S$. Consider the
linear program with unrestricted real variables $x_i$ and $t$:
$$\min t \quad\text{subject to}\quad \sum_{i \in N} x_i = v(N),\qquad
  \sum_{i \in S} x_i + t \ge v(S) \quad (\varnothing \ne S \subsetneq N).$$
Then:
1. its optimal value is $\varepsilon_0(v)$, and it is attained: $\varepsilon_0(v)$ is the least
   $t$ of a feasible pair $(x, t)$;
2. its optimal payoff vectors, the $x$ with $(x, \varepsilon_0(v))$ feasible, are exactly the
   least core;
3. for every real $t$, the strong $t$-core, the set of efficient payoff vectors at which every
   proper nonempty coalition has excess at most $t$, is nonempty if and only if
   $t \ge \varepsilon_0(v)$;
4. in particular the core, the set of efficient payoff vectors $x$ with
   $\sum_{i \in S} x_i \ge v(S)$ for every coalition $S$, is nonempty if and only if
   $\varepsilon_0(v) \le 0$.

Source's version: Benedek, Fliege and Nguyen define the least core as the relaxed core for the
smallest slack $\varepsilon^*$ for which it is nonempty (Section 2.1), and Li and Conitzer as the
nonempty relaxed core with the minimum slack, which can be positive or nonpositive, depending on
whether the core is empty or not (Definition 1). Derived here: the description by the linear
program, and the criteria 3 and 4 for the least-core value defined as the minimum of the largest
excess.

Source: M. Benedek, J. Fliege and T.-D. Nguyen, *Finding and verifying the nucleolus of
cooperative games*, Mathematical Programming 190 (2021), 135–170, Sections 1 and 2.1 (the
published version, open access, the version read); C. Li and V. Conitzer, *Cooperative Game
Solution Concepts That Maximize Stability under Noise*, AAAI 2015, Definition 1 (the published
version, open access, the version read). -/
theorem leastCore_linearProgram (v : CoopGame Player) (hcard : 2 ≤ Fintype.card Player) :
    IsLeast {t | ∃ x : Player → ℝ, ∑ i, x i = v.charFun Set.univ ∧
        ∀ S ∈ properCoalitions, v.charFun (S : Set Player) ≤ ∑ i ∈ S, x i + t}
      (leastCoreValue v hcard) ∧
    (∀ x : Player → ℝ, (∑ i, x i = v.charFun Set.univ ∧ ∀ S ∈ properCoalitions,
        v.charFun (S : Set Player) ≤ ∑ i ∈ S, x i + leastCoreValue v hcard) ↔
      x ∈ (leastCore v hcard).1) ∧
    (∀ t : ℝ, (strongEpsilonCore v t).Nonempty ↔ leastCoreValue v hcard ≤ t) ∧
    ((∃ x, BondarevaShapleyWanted.IsCoreAllocation v x) ↔ leastCoreValue v hcard ≤ 0) := by
  obtain ⟨⟨xs, hxsPI, hmin⟩, -, hleast⟩ := exists_isMinOn_largestExcess v hcard
  have hε : leastCoreValue v hcard = largestExcess v hcard xs :=
    hleast.unique ⟨⟨xs, hxsPI, rfl⟩, by rintro _ ⟨y, hy, rfl⟩; exact hmin hy⟩
  have hlow : ∀ y ∈ preimputations v, leastCoreValue v hcard ≤ largestExcess v hcard y := by
    intro y hy
    rw [hε]
    exact hmin hy
  -- the strong `t`-core is the set of efficient payoff vectors with largest excess at most `t`
  have hcore : ∀ t, ∀ x, x ∈ strongEpsilonCore v t ↔
      x ∈ preimputations v ∧ largestExcess v hcard x ≤ t := by
    intro t x
    change (x ∈ preimputations v ∧ ∀ S ∈ properCoalitions, excess v x S ≤ t) ↔ _
    unfold largestExcess
    rw [sup'_le_iff]
  have h3 : ∀ t : ℝ, (strongEpsilonCore v t).Nonempty ↔ leastCoreValue v hcard ≤ t := by
    intro t
    constructor
    · rintro ⟨x, hx⟩
      obtain ⟨hxPI, hxt⟩ := (hcore t x).mp hx
      exact (hlow x hxPI).trans hxt
    · intro ht
      exact ⟨xs, (hcore t xs).mpr ⟨hxsPI, hε ▸ ht⟩⟩
  refine ⟨⟨⟨xs, hxsPI, (forall_le_sum_add_iff v hcard xs _).mpr hε.ge⟩, ?_⟩, ?_, h3, ?_⟩
  · rintro t ⟨x, hxPI, hx⟩
    exact (hlow x hxPI).trans ((forall_le_sum_add_iff v hcard x t).mp hx)
  · intro x
    rw [(leastCore v hcard).2 x, forall_le_sum_add_iff v hcard x]
    constructor
    · rintro ⟨hxPI, hx⟩
      exact ⟨hxPI, fun y hy => hx.trans (hlow y hy)⟩
    · rintro ⟨hxPI, hx⟩
      exact ⟨hxPI, (hx xs hxsPI).trans hε.ge⟩
  · -- the core is the strong `0`-core
    have hcore0 : ∀ x, BondarevaShapleyWanted.IsCoreAllocation v x ↔ x ∈ strongEpsilonCore v 0 := by
      intro x
      change (_ ∧ _) ↔ (x ∈ preimputations v ∧ ∀ S ∈ properCoalitions, excess v x S ≤ 0)
      constructor
      · rintro ⟨hsum, hS⟩
        refine ⟨hsum, fun S _ => ?_⟩
        unfold excess
        linarith [hS S]
      · rintro ⟨hsum, hS⟩
        refine ⟨hsum, fun S => ?_⟩
        by_cases hS0 : S = ∅
        · rw [hS0, coe_empty, v.empty, sum_empty]
        · by_cases hSu : S = univ
          · rw [hSu, coe_univ]
            exact hsum.ge
          · have h := hS S ((mem_properCoalitions S).mpr ⟨nonempty_iff_ne_empty.mpr hS0, hSu⟩)
            unfold excess at h
            linarith
    rw [← h3 0]
    exact ⟨fun ⟨x, hx⟩ => ⟨x, (hcore0 x).mp hx⟩, fun ⟨x, hx⟩ => ⟨x, (hcore0 x).mpr hx⟩⟩

end MathlibExt.GameTheory.LeastCoreWanted
