/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Order.SplitInterval.Records
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Tactic

/-!
# Large jumps across adjacent twins
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped Topology
namespace Topology.SplitInterval

local notation "O" => Set.Ioo (0 : ℝ) 1
local notation "R(" S ")" => {p // p ∈ records S}

variable {S : Set O} {M : Type*}

/-- **The jump set** of a function $f$ from the $S$-split interval to any type: the interior
coordinates $s\in(0,1)$ at which $f$ takes different values on the lower mark $s^-$ and the
upper mark $s^+$, that is, $f(s^-)\ne f(s^+)$.

Source: introduced here, for the partially split intervals of this module. -/
abbrev jumps (f : R(S) → M) : Set O :=
  {s | f (mark S (level s) false) ≠ f (mark S (level s) true)}

lemma jumps_subset (f : R(S) → M) : jumps f ⊆ S := by
  intro s hs; have ne : mark S (level s) false ≠ mark S (level s) true := fun e => hs (congrArg f e)
  obtain ⟨t, ht⟩ := (marked_fibers S _).2.mp ne; exact level_injective ht ▸ t.property

section
variable [PseudoMetricSpace M]
/-- For a function $f$ from the $S$-split interval to a pseudometric space and a real number
$\varepsilon$, the interior coordinates $s\in(0,1)$ with $d(f(s^-),f(s^+))\ge\varepsilon$, where
$s^-$ and $s^+$ are the lower and upper marks over $s$.

Source: introduced here, for the partially split intervals of this module. -/
abbrev large (f : R(S) → M) (ε : ℝ) : Set O :=
  {s | ε ≤ dist (f (mark S (level s) false)) (f (mark S (level s) true))}

/-- **Only finitely many split pairs have images a fixed positive distance apart.**
For a continuous function from a partially split compact interval into a pseudometric space,
and each $\varepsilon>0$, only finitely many interior coordinates have lower and upper
images at distance at least $\varepsilon$. No separability or monotonicity is assumed.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem finite_large (f : C(R(S), M)) {ε : ℝ} (pos : 0 < ε) : (large f ε).Finite := by
  classical
  let K : Set (R(S) × R(S)) := {p | base p.1 = base p.2 ∧ ε ≤ dist (f p.1) (f p.2)}
  have cl : IsClosed K :=
    (isClosed_eq (base_cont.comp continuous_fst) (base_cont.comp continuous_snd)).inter
      (isClosed_le continuous_const
        ((f.continuous.comp continuous_fst).dist (f.continuous.comp continuous_snd)))
  let U (t : S) : Set (R(S) × R(S)) := {p | bit p.1 t ≠ bit p.2 t}
  have op (t : S) : IsOpen (U t) :=
    isOpen_ne_fun ((bit_cont t).comp continuous_fst) ((bit_cont t).comp continuous_snd)
  have cov : K ⊆ ⋃ t, U t := by
    rintro ⟨p, q⟩ ⟨same, big⟩; apply mem_iUnion.mpr; by_contra! no
    have eq := eq_record same (fun t => by simpa [U] using no t)
    rw [eq, dist_self] at big; exact pos.not_ge big
  obtain ⟨F, sub⟩ := cl.isCompact.elim_finite_subcover U op cov
  apply (F.finite_toSet.image (Subtype.val : S → O)).subset
  intro s hs
  have kp : (mark S (level s) false, mark S (level s) true) ∈ K := ⟨rfl, hs⟩
  obtain ⟨t, ht, diff⟩ := mem_iUnion₂.mp (sub kp); refine ⟨t, ht, ?_⟩; by_contra ne
  exact diff (equal_off (p := mark S (level s) false) (q := mark S (level s) true) rfl t
    (fun eq => ne (level_injective eq).symm))

end


/-- **A continuous metric-valued function distinguishes at most countably many twins.**
The set of interior coordinates where the upper and lower images differ under a continuous
map to a metric space is countable and lies in the prescribed splitting set.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem countable_jumps [MetricSpace M] (f : C(R(S), M)) : (jumps f).Countable ∧ jumps f ⊆ S := by
  refine ⟨?_, jumps_subset f⟩
  apply (countable_iUnion fun n : ℕ =>
    (finite_large f (ε := 1/((n : ℝ)+1)) (by positivity)).countable).mono
  intro s hs; have pos := dist_pos.mpr hs; obtain ⟨n, small⟩ := exists_nat_one_div_lt pos
  exact mem_iUnion.mpr ⟨n, small.le⟩

end Topology.SplitInterval
