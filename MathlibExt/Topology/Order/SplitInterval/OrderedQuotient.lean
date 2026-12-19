/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Order.SplitInterval.Order
public import MathlibExt.Topology.Order.SplitInterval.Forget
public import Counterexamples.SeparableNotSecondCountable
public import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Tactic

/-!
# The quotient of the endpoint-trimmed doubled interval
-/

public noncomputable section

open Set Function Filter Topology TopologicalSpace unitInterval
open scoped Topology
namespace Topology.SplitInterval

local notation "O" => Set.Ioo (0 : ℝ) 1
local notation "R(" S ")" => {p // p ∈ records S}

local notation "K" => Icc (toLex ((0 : ℝ), true)) (toLex ((1 : ℝ), false))
local notation "U" => (Set.univ : Set O)
attribute [local instance] splitOrder ordered_topology

/-- The ordinary coordinate of a point $z=(x,b)$ of the closed lexicographic interval $K$ from the
point $(0,1)$ to the point $(1,0)$ of $\mathbb R\times\{0,1\}$ (lexicographic order, with $0<1$ in
the second factor): its first component $x$, which lies in $[0,1]$.

Source: introduced here, for the partially split intervals of this module. -/
abbrev coord (z : K) : I :=
  ⟨(ofLex z.val).1, Prod.Lex.monotone_fst _ _ z.property.1, Prod.Lex.monotone_fst _ _ z.property.2⟩

/-- Sends a point $z=(x,b)$ of the closed lexicographic interval $K$ from the point $(0,1)$ to the
point $(1,0)$ of $\mathbb R\times\{0,1\}$ to the mark over $x$ with side $b$ in the fully split
interval, the $(0,1)$-split interval in which every interior point is split.

Source: introduced here, for the partially split intervals of this module. -/
abbrev readPair (z : K) : R(U) := mark U (coord z) (ofLex z.val).2

private lemma inside_of_twins {v w : K} (eq : coord v = coord w)
    (lo : (ofLex v.val).2 = false) (hi : (ofLex w.val).2 = true) : (coord v : ℝ) ∈ O := by
  constructor
  · rcases Prod.Lex.le_iff.mp v.property.1 with h | ⟨_, h⟩
    · exact h
    · change true ≤ _ at h; rw [lo] at h; contradiction
  · rcases Prod.Lex.le_iff.mp w.property.2 with h | ⟨_, h⟩
    · change (coord v : ℝ) < 1; rw [eq]; exact h
    · change _ ≤ false at h; rw [hi] at h; contradiction

lemma read_inc : StrictMono readPair := by
  intro v w h; rcases Prod.Lex.lt_iff.mp (show v.val < w.val from h) with less | ⟨same, side⟩
  · exact base_lt (p := readPair v) (q := readPair w) less
  · obtain ⟨lo, hi⟩ := Bool.lt_iff.mp side
    have e : coord v = coord w := Subtype.ext same
    let s : O := ⟨(coord v).val, inside_of_twins e lo hi⟩
    have diff := (marked_fibers U (coord v)).2.mpr ⟨⟨s, trivial⟩, rfl⟩
    change mark U (coord v) _ < mark U (coord w) _
    rw [lo, hi, ← e]; exact lt_of_le_of_ne (mark_mono ..) diff

private def chooseSide (x : I) (b : Bool) : Bool :=
  if x = 0 then true else if x = 1 then false else b

private def asLex (x : I) (b : Bool) : K := by
  refine ⟨toLex ((x : ℝ), chooseSide x b),
    Prod.Lex.toLex_le_toLex.mpr ?_, Prod.Lex.toLex_le_toLex.mpr ?_⟩
  · by_cases h : x = 0
    · subst x; exact Or.inr ⟨rfl, by simp [chooseSide]⟩
    · exact Or.inl (lt_of_le_of_ne x.property.1 (fun h' => h (Subtype.ext h'.symm)))
  · by_cases h : x = 1
    · subst x; exact Or.inr ⟨rfl, by simp [chooseSide]⟩
    · exact Or.inl (lt_of_le_of_ne x.property.2 (fun h' => h (Subtype.ext h')))

private lemma read_asLex (x : I) (b : Bool) : readPair (asLex x b) = mark U x b := by
  change mark U x (chooseSide x b) = mark U x b
  by_cases lo : x = 0
  · subst x; have eq := mark_eq_of_absent (T := U) (x := 0) (by
      rintro ⟨s, e⟩; exact s.val.property.1.ne' (congrArg (fun t : I => t.val) e.symm))
    cases b <;> simp [chooseSide, eq]
  by_cases hi : x = 1
  · subst x; have eq := mark_eq_of_absent (T := U) (x := 1) (by
      rintro ⟨s, e⟩; exact s.val.property.2.ne (congrArg (fun t : I => t.val) e.symm))
    cases b <;> simp [chooseSide, eq]
  simp [chooseSide, lo, hi]

lemma read_surjective : Surjective readPair := by
  intro p; obtain ⟨b, e⟩ := mark_cases p
  exact ⟨asLex (base p) b, (read_asLex ..).trans e.symm⟩

/-- **The fully split interval as a doubled interval.** The homeomorphism from the closed
lexicographic interval $K$ from the point $(0,1)$ to the point $(1,0)$ of $\mathbb R\times\{0,1\}$
(lexicographic order, with $0<1$ in the second factor), with the subspace topology of the order
topology, onto the fully split interval with its record topology, sending $(x,b)$ to the mark
over $x$ with side $b$.

Source: introduced here, for the partially split intervals of this module. -/
@[expose]
def fullChart : K ≃ₜ R(U) :=
  (StrictMono.orderIsoOfSurjective readPair read_inc read_surjective).toHomeomorph

lemma full_read (z : K) : fullChart z = mark U (coord z) (ofLex z.val).2 := rfl

/-- **Every partially split interval is a marked quotient of the doubled ordered interval.**
Take the closed lexicographic interval from the upper copy of zero to the lower copy of one
in the doubled real line $\mathbb R\times\{0,1\}$, ordered lexicographically with $0<1$ in the
second factor and given its order topology; the interval carries the subspace topology. For
every interior splitting set $S$, there is a quotient map from this interval onto the $S$-split
compactum, with its record topology. It sends each point to the mark with its ordinary
coordinate and its side; for the full interior splitting set the marked map is a homeomorphism.

Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§7′7, 7.P and 7.12, printed p. 39, for context on the order topology only.
The result for partially split intervals is derived here. -/
theorem native_quotient (S : Set O) :
    (∃ q : C(K, R(S)), IsQuotientMap q ∧ ∀ z, q z = mark S (coord z) (ofLex z.val).2) ∧
    ∃ e : K ≃ₜ R(U), ∀ z, e z = mark U (coord z) (ofLex z.val).2 := by
  let h : S ⊆ U := subset_univ _
  refine ⟨⟨(forget h).comp ⟨fullChart, fullChart.continuous⟩,
    (erase_quotient h).comp fullChart.isQuotientMap, ?_⟩,
    ⟨fullChart, full_read⟩⟩
  intro z; exact forget_mark h _ _

end Topology.SplitInterval
