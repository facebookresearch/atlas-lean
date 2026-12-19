/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Set
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Maximum agreement subtrees of balanced phylogenetic trees

Addresses in a complete binary tree are strings of left/right choices. The first
coordinate at which three paths do not all agree determines the displayed rooted triple.
Comparing these triples on a subset compares the reduced, unordered, leaf-labelled trees:
a rooted binary tree is determined by its displayed triples, also after restriction.

For the exact family, write `u = 2^k - k - 1`. A label consists of two `u`-bit words
(row and column) and a rank. The two trees read the row and the column first, respectively.
Within each row-column cell, one rank peels off at each branching level, in opposite
orders in the two trees. At most two labels per cell can therefore agree. At each of the
first `u` levels at most two joint children of any occupied block can remain in an agreement;
the diagonal cells together attain the resulting bound `2 * 2^u`.

Grafting the 2,048-leaf pair instead gives a different family: projection bounds the number
of occupied outer leaves, and restriction bounds the contribution of each occupied fiber.
-/

@[expose] public section

namespace Phylogenetics.BalancedMAST

/-- A balanced rooted binary tree of height `h` on labels `X` bijects the labels with the
binary strings of length `h`. The two symbols order the children only to name their addresses.
For `h = 0` the only address is the empty string.
Sources: Bordewich et al., arXiv:2005.07357, §1, definition of a balanced tree. -/
structure BalancedTree (X : Type*) (h : ℕ) where
  /-- The binary path to each label, padded with false beyond its last edge.
Sources: Bordewich et al., arXiv:2005.07357, §1; zero padding is an encoding convention. -/
  bit : X → ℕ → Bool
  /-- All coordinates at or beyond the height are false, so they carry no additional data.
Sources: Bordewich et al., arXiv:2005.07357, §1; zero padding is an encoding convention. -/
  padded : ∀ x i, h ≤ i → bit x i = false
  /-- Each binary address of length `h` belongs to exactly one label.
Sources: Bordewich et al., arXiv:2005.07357, §1. -/
  bijective : Function.Bijective (fun x (i : Fin h) => bit x i)

/-- At the first coordinate below the height where the three paths do not all agree, this
address test asks whether `x` and `y` go together and `z` goes the other way. It does not
require distinct labels: for example, it can hold when `x = y ≠ z`. Only for three pairwise
distinct labels does it mean that the tree displays the rooted triple `xy|z`; `Agrees`
imposes this distinctness condition.
Sources: Bordewich et al., arXiv:2005.07357, §§1–2 (restrictions and rooted triples). -/
def Displays {X : Type*} {h : ℕ} (S : BalancedTree X h) (x y z : X) : Prop :=
  ∃ i < h, (∀ j < i, S.bit x j = S.bit y j ∧ S.bit x j = S.bit z j) ∧
    S.bit x i = S.bit y i ∧ S.bit x i ≠ S.bit z i

/-- Two balanced trees on the same labels agree on `Y` when all rooted triples on distinct
members of `Y` coincide. This compares the restricted trees without ordering their children
or retaining unary vertices. Empty, singleton and two-label sets always agree.
Sources: Bordewich et al., arXiv:2005.07357, §§1–2; Semple and Steel, *Phylogenetics*
(2003), rooted triples. -/
def Agrees {X : Type*} {h g : ℕ} (S : BalancedTree X h) (T : BalancedTree X g)
    (Y : Finset X) : Prop :=
  ∀ x ∈ Y, ∀ y ∈ Y, ∀ z ∈ Y, x ≠ y → x ≠ z → y ≠ z → (Displays S x y z ↔ Displays T x y z)

/-- On a finite common label set, the maximum agreement subtree size is the largest
cardinality of a subset on which the two balanced trees agree.
Sources: Bordewich et al., arXiv:2005.07357, §1, definition of `mast`. -/
noncomputable def mast {X : Type*} [Fintype X] {h g : ℕ}
    (S : BalancedTree X h) (T : BalancedTree X g) : ℕ := by
  classical
  exact (Finset.univ.filter (Agrees S T)).sup Finset.card

private theorem excludes {X : Type*} {h i : ℕ} {T : BalancedTree X h} {x y z : X}
    (before : ∀ j < i, T.bit x j = T.bit z j) (split : T.bit x i ≠ T.bit y i) :
    ¬ Displays T x y z := by
  rintro ⟨d, -, hd, hxy, hxz⟩
  rcases lt_trichotomy d i with h | rfl | h
  · exact hxz (before d h)
  · exact split hxy
  · exact split (hd i h).1

private abbrev Word (k : ℕ) := Fin k → Bool

private def spike {k : ℕ} (r : Fin (k + 1)) : Word k := fun i => decide (r.val = i.val)

private theorem spike_injective (k : ℕ) : Function.Injective (@spike k) := by
  intro a b hab
  by_contra hne
  have hne' : a.val ≠ b.val := fun he => hne (Fin.ext he)
  by_cases ha : a.val < k
  · have h := congrFun hab ⟨a.val, ha⟩
    simp [spike, Ne.symm hne'] at h
  · have hb : b.val < k := by omega
    have h := congrFun hab ⟨b.val, hb⟩
    simp [spike, hne'] at h

/-- Complete the last `k+1` prescribed words (the zero word and the unit words) to a
bijection. The earlier ranks can use the remaining words in any order. -/
private theorem palette (u k : ℕ) (hu : u + (k + 1) = 2 ^ k) :
    ∃ e : Fin (u + (k + 1)) ≃ Word k,
      ∀ (r : Fin (u + (k + 1))), u ≤ r.val → ∀ i : Fin k, e r i = decide (r.val = u + i.val) := by
  classical
  let A : Set (Word k) := Set.range (@spike k)
  let star : Fin (k + 1) ≃ A := Equiv.ofInjective _ (spike_injective k)
  have hc : Fintype.card (↥Aᶜ : Type) = u := by
    rw [Fintype.card_compl_set, ← Fintype.card_congr star]
    simp [Word]
    omega
  let rest : Fin u ≃ (↥Aᶜ : Type) := Fintype.equivOfCardEq (by simpa using hc.symm)
  let e := finSumFinEquiv.symm.trans ((rest.sumCongr star).trans
    ((Equiv.sumComm _ _).trans (Equiv.Set.sumCompl A)))
  refine ⟨e, ?_⟩
  intro r hr i
  let j : Fin (k + 1) := ⟨r.val - u, by omega⟩
  have hj : r = Fin.natAdd u j := Fin.ext (by dsimp [j]; omega)
  rw [hj]
  simp [e, star, spike, finSumFinEquiv_symm_apply_natAdd, Equiv.Set.sumCompl,
    Equiv.sumCompl, Equiv.ofInjective, Equiv.ofLeftInverse]

private abbrev Labels (u k : ℕ) := Word u × Word u × Fin (u + (k + 1))

private def flip (s b : Bool) : Bool := if s then !b else b

private theorem flip_cancel (s : Bool) : Function.Injective (flip s) := by
  cases s <;> decide

private def raw {u k : ℕ} (e : Fin (u + (k + 1)) ≃ Word k) (x : Labels u k) (i : ℕ) : Bool :=
  if h₀ : i < u then x.1 ⟨i, h₀⟩
  else if h₁ : i < u + u then
    flip (decide (x.2.2.val = i - u)) (x.2.1 ⟨i - u, by omega⟩)
  else if h₂ : i < u + u + k then e x.2.2 ⟨i - (u + u), by omega⟩
  else false

private def swap {u k : ℕ} (x : Labels u k) : Labels u k := (x.2.1, x.1, x.2.2.rev)

private theorem swap_swap {u k : ℕ} (x : Labels u k) : swap (swap x) = x := by simp [swap]

private theorem raw_injective {u k : ℕ} (e : Fin (u + (k + 1)) ≃ Word k) :
    Function.Injective (fun x (i : Fin (u + u + k)) => raw e x i) := by
  rintro ⟨a, b, r⟩ ⟨a', b', r'⟩ h
  have hr : r = r' := by
    apply e.injective
    funext i
    have he := congrFun h ⟨u + u + i.val, by omega⟩
    simpa [raw, show ¬u + u + i.val < u by omega, show ¬u + u + i.val < u + u by omega] using he
  subst r'
  congr 1
  · funext i
    have he := congrFun h ⟨i.val, by omega⟩
    simpa [raw, i.isLt] using he
  · congr 1
    funext i
    have he := congrFun h ⟨u + i.val, by omega⟩
    apply flip_cancel (decide (r.val = i.val))
    simpa [raw, show ¬ u + i.val < u by omega, show u + i.val < u + u by omega] using he

private def leftTree {u k : ℕ} (hu : u + (k + 1) = 2 ^ k) (e : Fin (u + (k + 1)) ≃ Word k) :
    BalancedTree (Labels u k) (u + u + k) where
  bit := raw e
  padded x i hi := by
    simp [raw, show ¬ i < u by omega, show ¬ i < u + u by omega, Nat.not_lt.mpr hi]
  bijective := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    exact ⟨raw_injective e, by simp [Labels, Word, hu, pow_add, Nat.mul_assoc]⟩

private def rightTree {u k : ℕ} (hu : u + (k + 1) = 2 ^ k) (e : Fin (u + (k + 1)) ≃ Word k) :
    BalancedTree (Labels u k) (u + u + k) where
  bit x := raw e (swap x)
  padded x := (leftTree hu e).padded (swap x)
  bijective := (leftTree hu e).bijective.comp (Function.bijective_iff_has_inverse.mpr
    ⟨swap, swap_swap, swap_swap⟩)

private def CommonPrefix {X : Type*} {h g : ℕ} (S : BalancedTree X h) (T : BalancedTree X g)
    (A : Finset X) (d : ℕ) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ i < d, S.bit x i = S.bit y i ∧ T.bit x i = T.bit y i

/-- On a pair of prefix blocks, at most two of the four next joint bit values are occupied. -/
private theorem common_cut {X : Type*} {h g d : ℕ} {S : BalancedTree X h} {T : BalancedTree X g}
    {Y A : Finset X} (agree : Agrees S T Y) (sub : A ⊆ Y) (hs : d < h)
    (pre : CommonPrefix S T A d) :
    ∃ p : X → Bool, ∀ x ∈ A, ∀ y ∈ A, p x = p y →
      S.bit x d = S.bit y d ∧ T.bit x d = T.bit y d := by
  classical
  by_cases const : ∀ x ∈ A, ∀ y ∈ A, S.bit x d = S.bit y d
  · exact ⟨fun x => T.bit x d, fun x hx y hy hp => ⟨const x hx y hy, hp⟩⟩
  push Not at const
  obtain ⟨a, ha, b, hb, hab⟩ := const
  refine ⟨fun x => S.bit x d, ?_⟩
  intro x hx y hy hxy
  refine ⟨hxy, ?_⟩
  by_contra hne
  obtain ⟨z, hz, hxz⟩ : ∃ z ∈ A, S.bit x d ≠ S.bit z d := by
    by_cases hh : S.bit x d = S.bit a d
    · exact ⟨b, hb, hh ▸ hab⟩
    · exact ⟨a, ha, hh⟩
  have yes : Displays S x y z := ⟨d, hs, fun j hj =>
    ⟨(pre x hx y hy j hj).1, (pre x hx z hz j hj).1⟩, hxy, hxz⟩
  have no := excludes (T := T) (fun j hj => (pre x hx z hz j hj).2) hne
  exact no ((agree x (sub hx) y (sub hy) z (sub hz) (fun hh => hne (hh ▸ rfl))
    (fun hh => hxz (hh ▸ rfl)) (fun hh => hxz (hxy.trans (hh ▸ rfl)))).1 yes)

private theorem count_blocks {X : Type*} {h g top : ℕ} {S : BalancedTree X h}
    {T : BalancedTree X g} {Y : Finset X} (agree : Agrees S T Y) (ht : top ≤ h)
    (base : ∀ A ⊆ Y, CommonPrefix S T A top → A.card ≤ 2) :
    ∀ m d, m + d = top → ∀ A ⊆ Y, CommonPrefix S T A d → A.card ≤ 2 ^ m * 2 := by
  classical
  intro m
  induction m with
  | zero =>
    intro d hd A hA pre
    simpa using base A hA (by simpa [← hd] using pre)
  | succ m ih =>
    intro d hd A hA pre
    obtain ⟨p, hp⟩ := common_cut agree hA (show d < h by omega) pre
    have piece (q : X → Prop) [DecidablePred q] (hc : ∀ x y, q x → q y → p x = p y) :
        (A.filter q).card ≤ 2 ^ m * 2 := by
      apply ih (d + 1) (by omega) _ (fun _ hx => hA (Finset.mem_filter.mp hx).1)
      intro x hx y hy i hi
      obtain ⟨hxA, hxq⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyA, hyq⟩ := Finset.mem_filter.mp hy
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact pre x hxA y hyA i hi
      · exact hp x hxA y hyA (hc x y hxq hyq)
    have h₁ := piece (fun x => p x = true) (fun _ _ hx hy => hx.trans hy.symm)
    have h₂ := piece (fun x => ¬ p x = true) (by
      intro x y hx hy
      cases px : p x <;> cases py : p y <;> simp_all)
    have sum := Finset.card_filter_add_card_filter_not (s := A) (fun x => p x = true)
    rw [pow_succ]
    omega

/-- Given any finite set `A` of available labels and two balanced trees on a common label
type, the restricted MAST size is the largest size of an agreement contained in `A`.
In particular the value is zero for disjoint pendant subtrees (no available common labels).
Sources: Bordewich et al., arXiv:2005.07357, §§1–2, equation (1). -/
noncomputable def mastOn {X : Type*} {h g : ℕ} (S : BalancedTree X h) (T : BalancedTree X g)
    (A : Finset X) : ℕ := by
  classical
  exact (A.powerset.filter (Agrees S T)).sup Finset.card

/-- For two balanced trees on the same finite label type, allowing every label recovers
the ordinary MAST size.
Sources: Bordewich et al., arXiv:2005.07357, §1, definition of `mast`. -/
theorem mastOn_univ {X : Type*} [Fintype X] {h g : ℕ} (S : BalancedTree X h)
    (T : BalancedTree X g) : mastOn S T Finset.univ = mast S T := by
  classical
  simp [mastOn, mast]

private theorem smaller {X : Type*} {h g : ℕ} {S : BalancedTree X h} {T : BalancedTree X g}
    {A B : Finset X} (ag : Agrees S T B) (hAB : A ⊆ B) : Agrees S T A :=
  fun x hx y hy z hz => ag x (hAB hx) y (hAB hy) z (hAB hz)

private theorem le_on {X : Type*} {h g : ℕ} {S : BalancedTree X h} {T : BalancedTree X g}
    {Y A : Finset X} (ha : Y ⊆ A) (ag : Agrees S T Y) : Y.card ≤ mastOn S T A := by
  classical
  exact Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ha, ag⟩)

private theorem attained {X : Type*} {h g : ℕ} (S : BalancedTree X h) (T : BalancedTree X g)
    (A : Finset X) : ∃ Y ⊆ A, Agrees S T Y ∧ mastOn S T A = Y.card := by
  classical
  have he : ∅ ∈ A.powerset.filter (Agrees S T) := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.empty_subset _), by simp [Agrees]⟩
  obtain ⟨Y, hY, eq⟩ := Finset.exists_mem_eq_sup _ ⟨∅, he⟩ Finset.card
  exact ⟨Y, Finset.mem_powerset.mp (Finset.mem_filter.mp hY).1, (Finset.mem_filter.mp hY).2, eq⟩

private theorem on_mono {X : Type*} {h g : ℕ} (S : BalancedTree X h) (T : BalancedTree X g)
    {A B : Finset X} (hAB : A ⊆ B) : mastOn S T A ≤ mastOn S T B := by
  obtain ⟨Y, hY, ag, eq⟩ := attained S T A
  exact eq ▸ le_on (hY.trans hAB) ag

private theorem root_iff {X : Type*} {h : ℕ} (S : BalancedTree X h) (hp : 0 < h) (x y z : X)
    (hm : ¬ (S.bit x 0 = S.bit y 0 ∧ S.bit x 0 = S.bit z 0)) :
    Displays S x y z ↔ S.bit x 0 = S.bit y 0 ∧ S.bit x 0 ≠ S.bit z 0 := by
  constructor
  · rintro ⟨i, -, before, eq, ne⟩
    cases i with
    | zero => exact ⟨eq, ne⟩
    | succ i => exact (hm (before 0 (by omega))).elim
  · exact fun ⟨eq, ne⟩ => ⟨0, hp, by simp, eq, ne⟩

private theorem join_parts {X : Type*} [DecidableEq X] {h g : ℕ} {S : BalancedTree X h}
    {T : BalancedTree X g} (hs : 0 < h) (ht : 0 < g) {U V : Finset X} (b : Bool)
    (agU : Agrees S T U) (agV : Agrees S T V)
    (hu : ∀ x ∈ U, S.bit x 0 = false ∧ T.bit x 0 = b)
    (hv : ∀ x ∈ V, S.bit x 0 = true ∧ T.bit x 0 = !b) : Agrees S T (U ∪ V) := by
  have bits (x : X) (hx : x ∈ U ∪ V) : T.bit x 0 = flip b (S.bit x 0) := by
    rcases Finset.mem_union.mp hx with hx | hx
    · rw [(hu x hx).1, (hu x hx).2]; cases b <;> rfl
    · rw [(hv x hx).1, (hv x hx).2]; cases b <;> rfl
  have side (x : X) (hx : x ∈ U ∪ V) :
      (S.bit x 0 = false → x ∈ U) ∧ (S.bit x 0 = true → x ∈ V) := by
    rcases Finset.mem_union.mp hx with hx | hx
    · simp [hx, (hu x hx).1]
    · simp [hx, (hv x hx).1]
  intro x hx y hy z hz xy xz yz
  by_cases same : S.bit x 0 = S.bit y 0 ∧ S.bit x 0 = S.bit z 0
  · cases hh : S.bit x 0 with
    | false =>
      exact agU x ((side x hx).1 hh) y ((side y hy).1 (same.1.symm.trans hh)) z
        ((side z hz).1 (same.2.symm.trans hh)) xy xz yz
    | true =>
      exact agV x ((side x hx).2 hh) y ((side y hy).2 (same.1.symm.trans hh)) z
        ((side z hz).2 (same.2.symm.trans hh)) xy xz yz
  · have rel {x y : X} (hx : x ∈ U ∪ V) (hy : y ∈ U ∪ V) :
        T.bit x 0 = T.bit y 0 ↔ S.bit x 0 = S.bit y 0 := by
      rw [bits x hx, bits y hy, (flip_cancel b).eq_iff]
    have diff : ¬ (T.bit x 0 = T.bit y 0 ∧ T.bit x 0 = T.bit z 0) :=
      fun hh => same ⟨(rel hx hy).1 hh.1, (rel hx hz).1 hh.2⟩
    simp only [root_iff S hs _ _ _ same, root_iff T ht _ _ _ diff, ne_eq, rel hx hy, rel hx hz]

private theorem classify (v : Bool → Bool × Bool) :
    (∃ b, ∀ i, (v i).1 = b) ∨ (∃ b, ∀ i, (v i).2 = b) ∨
      (∃ b, ∀ i, (v i).2 = flip b (v i).1) := by decide +revert

/-- For two positive-height balanced trees on a common label type and any finite available
label set `A`, the optimum is the maximum of six values: two sums for the two matchings
of the root children, and four single-child restrictions. A cell consists of the labels in
`A` taking the indicated bit in each tree; a row or column restricts only one tree.
Sources: Bordewich et al., arXiv:2005.07357, §2, equation (1), citing Steel and Warnow. -/
theorem mastOn_recurrence {X : Type*} {h g : ℕ} (S : BalancedTree X h) (T : BalancedTree X g)
    (hs : 0 < h) (ht : 0 < g) (A : Finset X) :
    let row := fun b : Bool => A.filter (fun x => S.bit x 0 = b)
    let col := fun b : Bool => A.filter (fun x => T.bit x 0 = b)
    let cell := fun b c : Bool => A.filter (fun x => S.bit x 0 = b ∧ T.bit x 0 = c)
    let M := mastOn S T
    M A = max (M (cell false false) + M (cell true true))
      (max (M (cell false true) + M (cell true false))
        (max (M (row false)) (max (M (row true)) (max (M (col false)) (M (col true)))))) := by
  classical
  intro row col cell M
  have low (b : Bool) : M (cell false b) + M (cell true (!b)) ≤ M A := by
    obtain ⟨U, hU, agU, eqU⟩ := attained S T (cell false b)
    obtain ⟨V, hV, agV, eqV⟩ := attained S T (cell true (!b))
    have hu := fun x hx => (Finset.mem_filter.mp (hU (x := x) hx)).2
    have hv := fun x hx => (Finset.mem_filter.mp (hV (x := x) hx)).2
    have dis : Disjoint U V := Finset.disjoint_left.mpr fun x hx hy => Bool.false_ne_true
      ((hu x hx).1.symm.trans (hv x hy).1)
    calc
      _ = U.card + V.card := congrArg₂ (· + ·) eqU eqV
      _ = (U ∪ V).card := (Finset.card_union_of_disjoint dis).symm
      _ ≤ _ := le_on (Finset.union_subset (hU.trans (Finset.filter_subset _ _))
        (hV.trans (Finset.filter_subset _ _))) (join_parts hs ht b agU agV hu hv)
  apply le_antisymm
  · obtain ⟨Y, hY, ag, eq⟩ := attained S T A
    change mastOn S T A ≤ _
    rw [eq]
    obtain ⟨p, hp⟩ := common_cut ag (A := Y) (d := 0) (by rfl) hs (by
      intro x hx y hy i hi; omega)
    let v (b : Bool) : Bool × Bool := if h : ∃ x ∈ Y, p x = b then
      (S.bit h.choose 0, T.bit h.choose 0) else (false, false)
    have vp (x : X) (hx : x ∈ Y) : v (p x) = (S.bit x 0, T.bit x 0) := by
      have hex : ∃ z ∈ Y, p z = p x := ⟨x, hx, rfl⟩
      simp only [v, hex, ↓reduceDIte]
      exact Prod.ext (hp _ hex.choose_spec.1 x hx hex.choose_spec.2).1
        (hp _ hex.choose_spec.1 x hx hex.choose_spec.2).2
    rcases classify v with ⟨b, hb⟩ | ⟨b, hb⟩ | ⟨b, hb⟩
    · have inc : Y ⊆ row b := fun x hx => Finset.mem_filter.mpr ⟨hY hx, by
        simpa only [vp x hx] using hb (p x)⟩
      have hl : Y.card ≤ M (row b) := le_on inc ag
      cases b <;> omega
    · have inc : Y ⊆ col b := fun x hx => Finset.mem_filter.mpr ⟨hY hx, by
        simpa only [vp x hx] using hb (p x)⟩
      have hl : Y.card ≤ M (col b) := le_on inc ag
      cases b <;> omega
    · have htBit (x : X) (hx : x ∈ Y) : T.bit x 0 = flip b (S.bit x 0) := by
        simpa only [vp x hx] using hb (p x)
      have cap (c : Bool) : (Y.filter (fun x => S.bit x 0 = c)).card ≤ M (cell c (flip b c)) := by
        apply le_on _ (smaller ag (Finset.filter_subset _ _))
        intro x hx
        obtain ⟨hy, hc⟩ := Finset.mem_filter.mp hx
        exact Finset.mem_filter.mpr ⟨hY hy, hc, (htBit x hy).trans (congrArg (flip b) hc)⟩
      have sum := Finset.card_filter_add_card_filter_not (s := Y) (fun x => S.bit x 0 = true)
      simp only [Bool.not_eq_true] at sum
      have lo := cap false
      have hi := cap true
      cases b <;> simp [flip] at lo hi <;> omega
  · have r (b : Bool) : M (row b) ≤ M A := on_mono S T (Finset.filter_subset _ _)
    have c (b : Bool) : M (col b) ≤ M A := on_mono S T (Finset.filter_subset _ _)
    exact max_le (low false) (max_le (low true)
      (max_le (r false) (max_le (r true) (max_le (c false) (c true)))))

private def PaletteLaw {u k : ℕ} (e : Fin (u + (k + 1)) ≃ Word k) : Prop :=
  ∀ r : Fin (u + (k + 1)), u ≤ r.val → ∀ i : Fin k, e r i = decide (r.val = u + i.val)

private def center {u : ℕ} (b : Word u) (j : ℕ) : Bool := if hj : j < u then b ⟨j, hj⟩ else false

private theorem raw_tail {u k : ℕ} {e : Fin (u + (k + 1)) ≃ Word k} (he : PaletteLaw e)
    (a b : Word u) (r : Fin (u + (k + 1))) {j : ℕ} (hj : j < u + k) (hr : j ≤ r.val) :
    raw e (a, b, r) (u + j) = flip (decide (r.val = j)) (center b j) := by
  by_cases h : j < u
  · simp [raw, center, h, show ¬ u + j < u by omega, show u + j < u + u by omega]
  · have hr' : u ≤ r.val := by omega
    have hd : u + j - (u + u) = j - u := by omega
    simp [raw, center, h, show ¬ u + j < u by omega, show ¬ u + j < u + u by omega,
      show u + j < u + u + k by omega, hd, he r hr', show u + (j - u) = j by omega, flip]

private theorem cell_triple {u k : ℕ} (hu : u + (k + 1) = 2 ^ k)
    {e : Fin (u + (k + 1)) ≃ Word k} (he : PaletteLaw e) (a b : Word u)
    {p q r : Fin (u + (k + 1))} (hpq : p < q) (hqr : q < r) :
    Displays (leftTree hu e) (a, b, q) (a, b, r) (a, b, p) := by
  have pq : p.val < q.val := hpq
  have qr : q.val < r.val := hqr
  have later (v : Fin (u + (k + 1))) (j : ℕ) (hv : j < v.val) :
      raw e (a, b, v) (u + j) = center b j := by
    rw [raw_tail he a b v (by omega) (by omega)]
    simp [flip, show v.val ≠ j by omega]
  refine ⟨u + p.val, by omega, ?_, ?_, ?_⟩
  · intro i hi
    change raw e _ i = raw e _ i ∧ raw e _ i = raw e _ i
    by_cases hh : i < u
    · simp [raw, hh]
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hh)
      rw [later q j (by omega), later r j (by omega), later p j (by omega)]
      exact ⟨rfl, rfl⟩
  · exact (later q p.val pq).trans (later r p.val (pq.trans qr)).symm
  · change raw e _ (u + p.val) ≠ raw e _ (u + p.val)
    rw [later q p.val pq, raw_tail he a b p (by omega) (by omega)]
    cases center b p.val <;> simp [flip]

private theorem cell_cap {u k : ℕ} (hu : u + (k + 1) = 2 ^ k)
    {e : Fin (u + (k + 1)) ≃ Word k} (he : PaletteLaw e) {Y : Finset (Labels u k)}
    (ag : Agrees (leftTree hu e) (rightTree hu e) Y) {A : Finset (Labels u k)}
    (sub : A ⊆ Y) (pre : CommonPrefix (leftTree hu e) (rightTree hu e) A u) : A.card ≤ 2 := by
  have coords {x y : Labels u k} (hx : x ∈ A) (hy : y ∈ A) : x.1 = y.1 ∧ x.2.1 = y.2.1 := by
    constructor
    · funext i
      simpa [leftTree, raw, i.isLt] using (pre x hx y hy i i.isLt).1
    · funext i
      simpa [rightTree, swap, raw, i.isLt] using (pre x hx y hy i i.isLt).2
  have inj {x y : Labels u k} (hx : x ∈ A) (hy : y ∈ A) (hxy : x ≠ y) : x.2.2 ≠ y.2.2 := by
    obtain ⟨h₁, h₂⟩ := coords hx hy
    exact fun eq => hxy (Prod.ext h₁ (Prod.ext h₂ eq))
  have forbid (x y z : Labels u k) (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A)
      (hxy : x.2.2 < y.2.2) (hyz : y.2.2 < z.2.2) : False := by
    obtain ⟨a, b, p⟩ := x
    obtain ⟨a', b', q⟩ := y
    obtain ⟨a'', b'', r⟩ := z
    obtain ⟨rfl, rfl⟩ := coords hx hy
    obtain ⟨rfl, rfl⟩ := coords hx hz
    have H := (ag _ (sub hy) _ (sub hz) _ (sub hx) (fun eq => hyz.ne (congrArg (·.2.2) eq))
      (fun eq => hxy.ne' (congrArg (·.2.2) eq))
      (fun eq => (hxy.trans hyz).ne' (congrArg (·.2.2) eq))).1 (cell_triple hu he _ _ hxy hyz)
    obtain ⟨d, -, before, -, split⟩ := cell_triple hu he b a (Fin.rev_lt_rev.mpr hyz)
      (Fin.rev_lt_rev.mpr hxy)
    exact excludes (T := rightTree hu e) (fun j hj => (before j hj).1) split H
  by_contra! h
  obtain ⟨x, y, z, hx, hy, hz, xy, xz, yz⟩ := Finset.two_lt_card_iff.mp h
  rcases lt_or_gt_of_ne (inj hx hy xy) with s | s
  · rcases lt_or_gt_of_ne (inj hy hz yz) with t | t
    · exact forbid x y z hx hy hz s t
    · rcases lt_or_gt_of_ne (inj hx hz xz) with v | v
      · exact forbid x z y hx hz hy v t
      · exact forbid z x y hz hx hy v s
  · rcases lt_or_gt_of_ne (inj hx hz xz) with t | t
    · exact forbid y x z hy hx hz s t
    · rcases lt_or_gt_of_ne (inj hy hz yz) with v | v
      · exact forbid y z x hy hz hx v t
      · exact forbid z y x hz hy hx v s

private def diag {u k : ℕ} (hk : 0 < k) (x : Word u × Fin 2) : Labels u k :=
  (x.1, x.1, ⟨x.2.val, by have := x.2.isLt; omega⟩)

private theorem diag_injective {u k : ℕ} (hk : 0 < k) : Function.Injective (@diag u k hk) := by
  intro x y h
  exact Prod.ext (congrArg (fun z : Labels u k => z.1) h)
    (Fin.ext (congrArg (fun z : Labels u k => z.2.2.val) h))

private theorem diag_agrees {u k : ℕ} (hk : 0 < k) (hu : u + (k + 1) = 2 ^ k)
    (e : Fin (u + (k + 1)) ≃ Word k) :
    Agrees (leftTree hu e) (rightTree hu e) (Finset.univ.image (@diag u k hk)) := by
  intro x hx y hy z hz hxy hxz hyz
  obtain ⟨⟨a, p⟩, -, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨⟨b, q⟩, -, rfl⟩ := Finset.mem_image.mp hy
  obtain ⟨⟨c, r⟩, -, rfl⟩ := Finset.mem_image.mp hz
  have dif : ¬ (a = b ∧ a = c) := by
    rintro ⟨rfl, rfl⟩
    have pq : p ≠ q := by rintro rfl; exact hxy rfl
    have pr : p ≠ r := by rintro rfl; exact hxz rfl
    have qr : q ≠ r := by rintro rfl; exact hyz rfl
    omega
  have top (x : Word u × Fin 2) (i : ℕ) (hi : i < u) :
      (leftTree hu e).bit (diag hk x) i = (rightTree hu e).bit (diag hk x) i := by
    simp [leftTree, rightTree, raw, swap, diag, hi]
  constructor <;> rintro ⟨i, hi, hpre, heq, hne⟩
  · have ht : i < u := by
      by_contra! hu'
      apply dif
      exact ⟨funext (fun j => by simpa [leftTree, diag, raw, j.isLt] using
        (hpre j (j.isLt.trans_le hu')).1), funext (fun j => by
        simpa [leftTree, diag, raw, j.isLt] using (hpre j (j.isLt.trans_le hu')).2)⟩
    exact ⟨i, hi, fun j hj => by simpa only [← top _ _ (hj.trans ht)] using hpre j hj,
      by simpa only [← top _ _ ht] using heq, by simpa only [← top _ _ ht] using hne⟩
  · have ht : i < u := by
      by_contra! hu'
      apply dif
      exact ⟨funext (fun j => by simpa [rightTree, swap, diag, raw, j.isLt] using
        (hpre j (j.isLt.trans_le hu')).1), funext (fun j => by
        simpa [rightTree, swap, diag, raw, j.isLt] using (hpre j (j.isLt.trans_le hu')).2)⟩
    exact ⟨i, hi, fun j hj => by simpa only [top _ _ (hj.trans ht)] using hpre j hj,
      by simpa only [top _ _ ht] using heq, by simpa only [top _ _ ht] using hne⟩

private theorem exact_mast {u k : ℕ} (hk : 0 < k) (hu : u + (k + 1) = 2 ^ k)
    {e : Fin (u + (k + 1)) ≃ Word k} (he : PaletteLaw e) :
    mast (leftTree hu e) (rightTree hu e) = 2 ^ u * 2 := by
  classical
  apply le_antisymm
  · apply Finset.sup_le_iff.mpr
    intro Y hY
    have ag := (Finset.mem_filter.mp hY).2
    exact count_blocks ag (top := u) (by omega) (fun _ hA hpre => cell_cap hu he ag hA hpre)
      u 0 (by omega) Y (by rfl) (by intro x hx y hy i hi; omega)
  · have mem : (Finset.univ.image (@diag u k hk)) ∈ Finset.univ.filter
        (Agrees (leftTree hu e) (rightTree hu e)) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, diag_agrees hk hu e⟩
    have hh := Finset.le_sup (f := Finset.card) mem
    simpa [mast, Finset.card_image_of_injective _ (diag_injective hk), Word] using hh

private theorem pow_bound (k : ℕ) : k + 1 ≤ 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ]; omega

/-- For every positive integer `k`, some pair of balanced rooted binary trees on the same
`2^(2^(k+1) - k - 2)` labels has maximum agreement subtree size exactly `2^(2^k - k)`.
Sources: Bordewich, Linz, Owen, St. John, Semple and Wicke, arXiv:2005.07357, Theorem 4.6. -/
theorem exists_exact_mast (k : ℕ) (hk : 0 < k) :
    ∃ (X : Type) (F : Fintype X) (S T : BalancedTree X (2 ^ (k + 1) - k - 2)),
      @Fintype.card X F = 2 ^ (2 ^ (k + 1) - k - 2) ∧
      @mast X F _ _ S T = 2 ^ (2 ^ k - k) := by
  let u := 2 ^ k - (k + 1)
  have bound := pow_bound k
  have hu : u + (k + 1) = 2 ^ k := by dsimp [u]; omega
  have hh : 2 ^ (k + 1) - k - 2 = u + u + k := by rw [pow_succ]; omega
  obtain ⟨e, he⟩ := palette u k hu
  rw [hh]
  refine ⟨Labels u k, inferInstance, leftTree hu e, rightTree hu e, ?_, ?_⟩
  · simpa [Word] using Fintype.card_of_bijective (leftTree hu e).bijective
  · rw [exact_mast hk hu he, show 2 ^ k - k = u + 1 by omega, pow_succ]

/-- For each positive integer `k`, dividing the exact MAST size of the family by the
square root of its leaf count gives `2^(1 - k/2)` (real division in the exponent).
Sources: Bordewich et al., arXiv:2005.07357, proof of Theorem 1.1 after Theorem 4.6. -/
theorem exact_mast_ratio (k : ℕ) (hk : 0 < k) :
    (2 : ℝ) ^ (2 ^ k - k : ℕ) / Real.sqrt ((2 : ℝ) ^ (2 ^ (k + 1) - k - 2 : ℕ)) =
      (2 : ℝ) ^ (1 - (k : ℝ) / 2) := by
  have ha : 2 * (2 ^ k - k : ℕ) + k = (2 ^ (k + 1) - k - 2 : ℕ) + 2 := by
    have h := pow_bound k
    rw [pow_succ]
    omega
  have ha' : 2 * ((2 ^ k - k : ℕ) : ℝ) + k = ((2 ^ (k + 1) - k - 2 : ℕ) : ℝ) + 2 := by
    exact_mod_cast ha
  rw [← Real.rpow_natCast, Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_sub (by norm_num : (0 : ℝ) < 2)]
  congr 1
  linarith

/-- Along natural `k` tending to infinity, the real factor `2^(1 - k/2)` tends to zero.
Sources: Bordewich et al., arXiv:2005.07357, proof of Theorem 1.1. -/
theorem tendsto_mast_ratio :
    Filter.Tendsto (fun k : ℕ => (2 : ℝ) ^ (1 - (k : ℝ) / 2)) Filter.atTop (nhds 0) := by
  let r := (2 : ℝ) ^ (-(1 / 2 : ℝ))
  have hr : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hlim := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ r) hr
  have eq (k : ℕ) : (2 : ℝ) ^ (1 - (k : ℝ) / 2) = 2 * r ^ k := by
    calc
      _ = (2 : ℝ) ^ (1 + (-(1 / 2 : ℝ)) * (k : ℝ)) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add (by norm_num : (0 : ℝ) < 2), Real.rpow_one,
                    Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  simpa only [eq, mul_zero] using
    (show Filter.Tendsto (fun k : ℕ => 2 * r ^ k) Filter.atTop (nhds (2 * 0)) from
      tendsto_const_nhds.mul hlim)

/-- For every real `c > 0`, there are two balanced rooted binary trees on the same finite
label set `X` with maximum agreement subtree size strictly less than `c * √|X|`.
Sources: Bordewich, Linz, Owen, St. John, Semple and Wicke, arXiv:2005.07357, Theorem 1.1. -/
theorem exists_mast_lt_mul_sqrt (c : ℝ) (hc : 0 < c) :
    ∃ (X : Type) (F : Fintype X) (h : ℕ) (S T : BalancedTree X h),
      (@mast X F _ _ S T : ℝ) < c * Real.sqrt (@Fintype.card X F) := by
  obtain ⟨k, hk, hratio⟩ := ((Filter.eventually_gt_atTop 0).and
    (tendsto_mast_ratio.eventually_lt_const hc)).exists
  obtain ⟨X, F, S, T, hX, hM⟩ := exists_exact_mast k hk
  refine ⟨X, F, _, S, T, ?_⟩
  rw [hM, hX]
  push_cast
  exact (div_lt_iff₀ (by positivity)).mp ((exact_mast_ratio k hk).trans_lt hratio)

/-- Replacing each leaf of a balanced tree of height `h` on `X` by the same balanced tree
of height `k` on `Y` gives a balanced tree of height `h+k` on pairs: concatenate the addresses.
Sources: construction derived here using the balanced-tree definition of Bordewich et al.,
arXiv:2005.07357, §1. -/
def graft {X Y : Type*} {h k : ℕ} (S : BalancedTree X h) (U : BalancedTree Y k) :
    BalancedTree (X × Y) (h + k) where
  bit p i := if i < h then S.bit p.1 i else U.bit p.2 (i - h)
  padded p i hi := by simp [show ¬ i < h by omega, U.padded _ _ (by omega : k ≤ i - h)]
  bijective := by
    constructor
    · intro x y eq
      apply Prod.ext
      · apply S.bijective.1
        funext i
        simpa [i.isLt] using congrFun eq ⟨i.val, by omega⟩
      · apply U.bijective.1
        funext i
        simpa [show ¬ h + i.val < h by omega] using congrFun eq ⟨h + i.val, by omega⟩
    · intro w
      obtain ⟨x, hx⟩ := S.bijective.2 (fun i => w ⟨i.val, by omega⟩)
      obtain ⟨y, hy⟩ := U.bijective.2 (fun i => w ⟨h + i.val, by omega⟩)
      refine ⟨(x, y), funext (fun i => ?_)⟩
      by_cases hi : i.val < h
      · simpa [hi] using congrFun hx ⟨i.val, hi⟩
      · simpa [hi, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using
          congrFun hy ⟨i.val - h, by omega⟩

private theorem outer_triple {X Y : Type*} {h k : ℕ} (S : BalancedTree X h) (U : BalancedTree Y k)
    (x y z : X × Y) (xy : x.1 ≠ y.1) :
    Displays (graft S U) x y z ↔ Displays S x.1 y.1 z.1 := by
  constructor
  · rintro ⟨i, -, bef, eq, ne⟩
    have hi : i < h := by
      by_contra! hh
      apply xy (S.bijective.1 _)
      funext j
      simpa [graft, j.isLt] using (bef j (j.isLt.trans_le hh)).1
    exact ⟨i, hi, fun j hj => by simpa [graft, hj.trans hi] using bef j hj,
      by simpa [graft, hi] using eq, by simpa [graft, hi] using ne⟩
  · rintro ⟨i, hi, bef, eq, ne⟩
    exact ⟨i, by omega, fun j hj => by simpa [graft, hj.trans hi] using bef j hj,
      by simpa [graft, hi] using eq, by simpa [graft, hi] using ne⟩

private theorem inner_triple {X Y : Type*} {h k : ℕ} (S : BalancedTree X h) (U : BalancedTree Y k)
    (a : X) (x y z : Y) : Displays (graft S U) (a, x) (a, y) (a, z) ↔ Displays U x y z := by
  constructor
  · rintro ⟨i, hi, bef, eq, ne⟩
    by_cases hh : i < h
    · simp [graft, hh] at ne
    · refine ⟨i - h, by omega, ?_, by simpa [graft, hh] using eq, by simpa [graft, hh] using ne⟩
      intro j hj
      simpa [graft, show ¬ h + j < h by omega] using bef (h + j) (by omega)
  · rintro ⟨i, hi, bef, eq, ne⟩
    refine ⟨h + i, by omega, ?_, by simpa [graft] using eq, by simpa [graft] using ne⟩
    intro j hj
    by_cases hh : j < h
    · simp [graft, hh]
    · simpa [graft, hh] using bef (j - h) (by omega)

/-- For two outer balanced trees on finite labels `X` and two inner balanced trees on finite
labels `Y`, the MAST of the two grafts is at most the product of the two MAST sizes. The
occupied outer labels agree, and the labels used in each occupied fiber agree independently.
Sources: derived here from agreement by restriction (Bordewich et al., arXiv:2005.07357, §1). -/
theorem mast_graft_le {X Y : Type*} [Fintype X] [Fintype Y] {h g k l : ℕ}
    (S : BalancedTree X h) (T : BalancedTree X g) (U : BalancedTree Y k) (V : BalancedTree Y l) :
    mast (graft S U) (graft T V) ≤ mast S T * mast U V := by
  classical
  apply Finset.sup_le_iff.mpr
  intro A hm
  have ag := (Finset.mem_filter.mp hm).2
  have proj : Agrees S T (A.image Prod.fst) := by
    intro x hx y hy z hz xy xz yz
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    simpa only [outer_triple S U p q r xy, outer_triple T V p q r xy] using
      ag p hp q hq r hr (fun eq => xy (congrArg Prod.fst eq))
        (fun eq => xz (congrArg Prod.fst eq)) (fun eq => yz (congrArg Prod.fst eq))
  have fiber (a : X) : (A.filter (fun p => p.1 = a)).card ≤ mast U V := by
    let B := A.filter (fun p => p.1 = a)
    have inj : Set.InjOn Prod.snd (B : Set (X × Y)) := by
      intro p hp q hq he
      exact Prod.ext ((Finset.mem_filter.mp hp).2.trans (Finset.mem_filter.mp hq).2.symm) he
    have hl {y : Y} (hy : y ∈ B.image Prod.snd) : (a, y) ∈ A := by
      obtain ⟨⟨b, z⟩, hz, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨hh, he⟩ := Finset.mem_filter.mp hz
      change b = a at he
      simpa only [← he] using hh
    have inner : Agrees U V (B.image Prod.snd) := by
      intro x hx y hy z hz xy xz yz
      simpa only [inner_triple] using ag _ (hl hx) _ (hl hy) _ (hl hz)
        (fun eq => xy (congrArg Prod.snd eq)) (fun eq => xz (congrArg Prod.snd eq))
        (fun eq => yz (congrArg Prod.snd eq))
    calc
      B.card = (B.image Prod.snd).card := (Finset.card_image_of_injOn inj).symm
      _ ≤ mastOn U V Finset.univ := le_on (Finset.subset_univ _) inner
      _ = _ := mastOn_univ U V
  have outer : (A.image Prod.fst).card ≤ mast S T :=
    (le_on (Finset.subset_univ _) proj).trans_eq (mastOn_univ S T)
  calc
    A.card ≤ mast U V * (A.image Prod.fst).card := A.card_le_mul_card_image _ (fun a _ => fiber a)
    _ ≤ mast U V * mast S T := Nat.mul_le_mul_left _ outer
    _ = _ := Nat.mul_comm _ _

/-- At every positive integer power `m` there exist balanced trees on `n = 2048^m` leaves
with MAST size at most `32^m = n^(5/11)`. This uses iterated grafts of the 2,048-leaf
example, a different family from Theorem 4.6.
Sources: Bordewich et al., arXiv:2005.07357, §3 (base pair); the iteration is derived here. -/
theorem exists_graft_power_mast (m : ℕ) (hm : 0 < m) :
    ∃ (X : Type) (F : Fintype X) (h : ℕ) (S T : BalancedTree X h),
      @Fintype.card X F = 2048 ^ m ∧ @mast X F _ _ S T ≤ 32 ^ m ∧
      (32 : ℝ) ^ m = (@Fintype.card X F : ℝ) ^ (5 / 11 : ℝ) := by
  obtain ⟨B, FB, S₀, T₀, n₀, M₀⟩ := exists_exact_mast 3 (by decide)
  let _ : Fintype B := FB
  change Fintype.card B = 2048 at n₀
  change mast S₀ T₀ = 32 at M₀
  have build : ∀ j : ℕ, ∃ (X : Type) (F : Fintype X) (h : ℕ) (S T : BalancedTree X h),
      @Fintype.card X F = 2048 ^ (j + 1) ∧ @mast X F _ _ S T ≤ 32 ^ (j + 1) := by
    intro j
    induction j with
    | zero => exact ⟨B, FB, _, S₀, T₀, by simpa using n₀, by simpa using M₀.le⟩
    | succ j ih =>
      obtain ⟨X, F, h, S, T, n, M⟩ := ih
      let _ : Fintype X := F
      refine ⟨X × B, inferInstance, _, graft S S₀, graft T T₀, ?_, ?_⟩
      · rw [Fintype.card_prod, n, n₀, pow_succ _ (j + 1)]
      · exact (mast_graft_le S T S₀ T₀).trans (by
          rw [M₀, pow_succ _ (j + 1)]
          exact Nat.mul_le_mul_right _ M)
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
  obtain ⟨X, F, h, S, T, n, M⟩ := build j
  refine ⟨X, F, h, S, T, n, M, ?_⟩
  rw [n, Nat.cast_pow]
  norm_num only [Nat.cast_ofNat]
  rw [show (2048 : ℝ) = 2 ^ 11 by norm_num, show (32 : ℝ) = 2 ^ 5 by norm_num,
    ← pow_mul, ← pow_mul, ← Real.rpow_natCast, ← Real.rpow_natCast (2 : ℝ),
    ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  push_cast
  ring

end Phylogenetics.BalancedMAST
