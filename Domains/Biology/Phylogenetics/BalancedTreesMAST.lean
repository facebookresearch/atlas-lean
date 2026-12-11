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
-/

@[expose] public section

namespace Phylogenetics.BalancedMAST

/-- A balanced rooted binary tree of height `h` on labels `X` bijects the labels with the
binary strings of length `h`. The two symbols order the children only to name their addresses.
For `h = 0` the only address is the empty string.
Sources: Bordewich et al., arXiv:2005.07357, §1, definition of a balanced tree. -/
structure BalancedTree (X : Type*) (h : ℕ) where
  /-- Binary choices along a label's path; only coordinates below the height are used.
  Sources: Bordewich et al., arXiv:2005.07357, §1. -/
  bit : X → ℕ → Bool
  /-- Each binary address of length `h` belongs to exactly one label.
  Sources: Bordewich et al., arXiv:2005.07357, §1. -/
  bijective : Function.Bijective (fun x (i : Fin h) => bit x i)

/-- For a balanced tree and labels `x,y,z`, the paths display `xy|z` when, at their first
nonconstant coordinate below the height, `x` and `y` go together and `z` goes the other way.
Sources: Bordewich et al., arXiv:2005.07357, §§1–2 (restrictions and rooted triples). -/
def Displays {X : Type*} {h : ℕ} (S : BalancedTree X h) (x y z : X) : Prop :=
  ∃ i < h, (∀ j < i, S.bit x j = S.bit y j ∧ S.bit x j = S.bit z j) ∧
    S.bit x i = S.bit y i ∧ S.bit x i ≠ S.bit z i

/-- Two balanced trees on the same labels agree on `Y` when all rooted triples on distinct
members of `Y` coincide. This compares the restricted trees without ordering their children
or retaining unary vertices. Empty, singleton and two-label sets always agree.
Sources: Bordewich et al., arXiv:2005.07357, §§1–2; Semple and Steel, *Phylogenetics*, §6.3. -/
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
  rintro ⟨a,b,r⟩ ⟨a',b',r'⟩ h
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
  bijective := by
    apply (Fintype.bijective_iff_injective_and_card _).2
    exact ⟨raw_injective e, by simp [Labels, Word, hu, pow_add, Nat.mul_assoc]⟩

private def rightTree {u k : ℕ} (hu : u + (k + 1) = 2 ^ k) (e : Fin (u + (k + 1)) ≃ Word k) :
    BalancedTree (Labels u k) (u + u + k) where
  bit x := raw e (swap x)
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
  push_neg at const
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

end Phylogenetics.BalancedMAST
