/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
import all MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard
import Mathlib.Tactic.Ring

/-!
# No fast Maker win for targets of at least five elements

Let $S = \{s_0 < s_1 < \dots < s_{n-1}\}$ be a finite set of $n \ge 5$ natural numbers. If Maker,
starting with no number claimed, wins the $S$-game within $n$ moves, then $S$, viewed as a set of
rationals, is symmetric (Lemma 1), of a type $(i, j)$ that is unique as $n \ge 4$ (Lemma 5). Call
a rational $z \notin X$ a completion of a finite set $X$ of rationals if $X \cup \{z\}$ is a copy
of $S$. As in the proof of Lemma 6, a set with two different completions is then a copy of
$S \setminus \{s_j\}$, and no set has three different completions. As $S \setminus \{s_j\}$ has
$n - 1 \ge 4$ elements, it has at most one symmetry type too, which gives: if $x_1 \ne x_2$ are
not in $X$ and both $X \cup \{x_1\}$ and $X \cup \{x_2\}$ are copies of $S \setminus \{s_j\}$,
then $X \cup \{x_1, x_2\}$ is a copy of $S$.

Breaker uses this right after Maker's $(n - 2)$-th selection. If there is a free number $x$ such
that two different numbers each complete a copy of $S$ together with $x$ and Maker's numbers,
Breaker claims one such $x$; otherwise he claims any free number. Whatever number Maker claims
next, at most one number that Breaker has not claimed then completes a copy of $S$ together with
Maker's numbers, and Breaker claims it. So Maker's $n$-th selection completes no copy of $S$.

The source proves the case $n = 5$ through the canonical forms of the three symmetry types and
reduces larger sets to it; the argument here covers every $n \ge 5$ at once.

## Main results

* `not_makerWinsWithin_card_of_five_le`: if $|S| \ge 5$, then, starting with no number claimed,
  Maker does not win the $S$-game within $|S|$ moves.

## References

* Hannah Alpert, Liam Barham, Brian Freidin, Ian Tan, and Alexandra Weiner,
  *Fast Winning Strategies in a Generalized van der Waerden Game*, INTEGERS 26 (2026),
  Article A40, Lemmas 1, 5 and 6 and Theorem 5.
* `MathlibExt.Combinatorics.FastVanDerWaerdenGameIsSymmetricOfMakerWinsWithinCard` supplies
  Lemma 1 (`isSymmetric_of_makerWinsWithin_card`) and the helpers `affine_injective`,
  `affine_eq_of_image_eq`, `ratCopy_of_equal_images`, `containsCopy_card_le`,
  `containsCopy_ratCopy` and `legal_response`; `MathlibExt.GameTheory.FastVanDerWaerdenGame`
  supplies Lemma 5 (`isSymmetricOfType_unique`).
-/

set_option autoImplicit false

namespace MetaMathlibExt.FastVanDerWaerdenGame

open Finset

/-! ### Erasures related by increasing affine maps -/

private theorem exists_orderEmbOfFin_eq {P : Finset ℚ} {u : ℚ} (hu : u ∈ P) :
    ∃ p : Fin P.card, P.orderEmbOfFin rfl p = u := by
  rw [← Set.mem_range, range_orderEmbOfFin]
  exact hu

private theorem isRatCopy_symm {A B : Finset ℚ} (h : IsRatCopy A B) : IsRatCopy B A := by
  obtain ⟨a, b, ha, rfl⟩ := h
  exact ratCopy_of_equal_images _ _ 1 0 a b one_pos ha (by simp)

-- If `u ≠ v` are in `P` and `P \ {u}` is a copy of `P \ {v}`, then `P` is symmetric of a type
-- whose two positions are those of `u` and `v`.
private theorem exists_isSymmetricOfType_of_erase {P : Finset ℚ} {u v : ℚ} (hu : u ∈ P)
    (hv : v ∈ P) (huv : u ≠ v) (h : IsRatCopy (P.erase v) (P.erase u)) :
    ∃ p q : Fin P.card, IsSymmetricOfType P p q ∧
      ((P.orderEmbOfFin rfl p = u ∧ P.orderEmbOfFin rfl q = v) ∨
        (P.orderEmbOfFin rfl p = v ∧ P.orderEmbOfFin rfl q = u)) := by
  obtain ⟨p, hp⟩ := exists_orderEmbOfFin_eq hu
  obtain ⟨q, hq⟩ := exists_orderEmbOfFin_eq hv
  have hpq : p ≠ q := by
    rintro rfl
    exact huv (hp.symm.trans hq)
  rcases lt_or_gt_of_ne hpq with hlt | hlt
  · refine ⟨p, q, ⟨hlt, ?_⟩, Or.inl ⟨hp, hq⟩⟩
    rw [hp, hq]
    exact h
  · refine ⟨q, p, ⟨hlt, ?_⟩, Or.inr ⟨hq, hp⟩⟩
    rw [hp, hq]
    exact isRatCopy_symm h

-- In a set of at least four rationals, at most one pair of distinct elements has erasures that
-- are copies of each other (Lemma 5).
private theorem erase_pair_unique {P : Finset ℚ} (hP : 4 ≤ P.card) {u v u' v' : ℚ}
    (hu : u ∈ P) (hv : v ∈ P) (huv : u ≠ v) (h : IsRatCopy (P.erase v) (P.erase u))
    (hu' : u' ∈ P) (hv' : v' ∈ P) (huv' : u' ≠ v')
    (h' : IsRatCopy (P.erase v') (P.erase u')) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := by
  obtain ⟨p, q, hs, hpq⟩ := exists_isSymmetricOfType_of_erase hu hv huv h
  obtain ⟨p', q', hs', hpq'⟩ := exists_isSymmetricOfType_of_erase hu' hv' huv' h'
  obtain ⟨rfl, rfl⟩ := isSymmetricOfType_unique P hP p q p' q' hs hs'
  rcases hpq with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ <;> rcases hpq' with ⟨h₃, h₄⟩ | ⟨h₃, h₄⟩
  · exact Or.inl ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₁.symm.trans h₃, h₂.symm.trans h₄⟩
  · exact Or.inr ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩
  · exact Or.inl ⟨h₂.symm.trans h₄, h₁.symm.trans h₃⟩

-- An increasing affine map that maps a set of at least two rationals onto itself is the
-- identity.
private theorem affine_eq_id_of_image_eq {X : Finset ℚ} (hX : 2 ≤ X.card) {a b : ℚ}
    (ha : 0 < a) (h : X.image (fun x => a * x + b) = X) : a = 1 ∧ b = 0 :=
  affine_eq_of_image_eq X hX a b 1 0 ha one_pos (by simpa using h)

/-! ### Completions to a copy -/

-- If `z ∉ R` and `insert z R` is the image of `P` under `x ↦ a x + b` with `a > 0`, then `z` is
-- the image of some `u ∈ P`, and `R` is the image of `P \ {u}`.
private theorem exists_of_insert_eq_image {P R : Finset ℚ} {z a b : ℚ} (ha : 0 < a)
    (hz : z ∉ R) (h : insert z R = P.image fun x => a * x + b) :
    ∃ u ∈ P, a * u + b = z ∧ (P.erase u).image (fun x => a * x + b) = R := by
  obtain ⟨u, hu, hzu⟩ := mem_image.mp (h ▸ mem_insert_self z R)
  refine ⟨u, hu, hzu, ?_⟩
  rw [image_erase (affine_injective a b ha), ← h, hzu, erase_insert hz]

-- Let `|P| ≥ 3`, and let `R` be the image of `P \ {u}` under `x ↦ a x + b` and of `P \ {u'}` under
-- `x ↦ c x + d`, with `a, c > 0` and `u ∈ P`. If the images of `u` and `u'` differ, then `u ≠ u'`
-- and `P \ {u}` is a copy of `P \ {u'}`.
private theorem ne_and_isRatCopy_of_completions {P R : Finset ℚ} (hP : 3 ≤ P.card)
    {u u' a b c d : ℚ} (hu : u ∈ P) (ha : 0 < a) (hc : 0 < c)
    (h : (P.erase u).image (fun x => a * x + b) = R)
    (h' : (P.erase u').image (fun x => c * x + d) = R) (hne : a * u + b ≠ c * u' + d) :
    u ≠ u' ∧ IsRatCopy (P.erase u') (P.erase u) := by
  refine ⟨?_, ratCopy_of_equal_images _ _ c d a b hc ha (h'.trans h.symm)⟩
  rintro rfl
  have hcard : 2 ≤ (P.erase u).card := by
    rw [card_erase_of_mem hu]
    omega
  obtain ⟨rfl, rfl⟩ := affine_eq_of_image_eq _ hcard a b c d ha hc (h.trans h'.symm)
  exact hne rfl

-- If `|P| ≥ 4`, no three different rationals outside `R` each complete `R` to a copy of `P`.
private theorem not_three_completions {P R : Finset ℚ} (hP : 4 ≤ P.card) {z₁ z₂ z₃ : ℚ}
    (h₁₂ : z₁ ≠ z₂) (h₁₃ : z₁ ≠ z₃) (h₂₃ : z₂ ≠ z₃)
    (hz₁ : z₁ ∉ R) (hz₂ : z₂ ∉ R) (hz₃ : z₃ ∉ R)
    (h₁ : IsRatCopy P (insert z₁ R)) (h₂ : IsRatCopy P (insert z₂ R))
    (h₃ : IsRatCopy P (insert z₃ R)) : False := by
  obtain ⟨a₁, b₁, ha₁, e₁⟩ := h₁
  obtain ⟨a₂, b₂, ha₂, e₂⟩ := h₂
  obtain ⟨a₃, b₃, ha₃, e₃⟩ := h₃
  obtain ⟨u₁, hu₁, rfl, f₁⟩ := exists_of_insert_eq_image ha₁ hz₁ e₁
  obtain ⟨u₂, hu₂, rfl, f₂⟩ := exists_of_insert_eq_image ha₂ hz₂ e₂
  obtain ⟨u₃, hu₃, rfl, f₃⟩ := exists_of_insert_eq_image ha₃ hz₃ e₃
  obtain ⟨n₁₂, c₁₂⟩ := ne_and_isRatCopy_of_completions (by omega) hu₁ ha₁ ha₂ f₁ f₂ h₁₂
  obtain ⟨n₁₃, c₁₃⟩ := ne_and_isRatCopy_of_completions (by omega) hu₁ ha₁ ha₃ f₁ f₃ h₁₃
  obtain ⟨n₂₃, -⟩ := ne_and_isRatCopy_of_completions (by omega) hu₂ ha₂ ha₃ f₂ f₃ h₂₃
  rcases erase_pair_unique hP hu₁ hu₂ n₁₂ c₁₂ hu₁ hu₃ n₁₃ c₁₃ with ⟨-, h⟩ | ⟨h, -⟩
  · exact n₂₃ h
  · exact n₁₃ h

-- Let `|P| ≥ 4`, let `w₁ ≠ w₂` be in `P`, and let `P \ {w₁}` be a copy of `P \ {w₂}`. If two
-- different rationals outside `R` each complete `R` to a copy of `P`, then `R` is a copy of
-- `P \ {w₂}`.
private theorem isRatCopy_erase_of_two_completions {P R : Finset ℚ} (hP : 4 ≤ P.card)
    {w₁ w₂ : ℚ} (hw₁ : w₁ ∈ P) (hw₂ : w₂ ∈ P) (hw : w₁ ≠ w₂)
    (hsym : IsRatCopy (P.erase w₂) (P.erase w₁)) {z z' : ℚ} (hzz : z ≠ z')
    (hz : z ∉ R) (hz' : z' ∉ R) (h : IsRatCopy P (insert z R))
    (h' : IsRatCopy P (insert z' R)) : IsRatCopy (P.erase w₂) R := by
  obtain ⟨a, b, ha, e⟩ := h
  obtain ⟨c, d, hc, e'⟩ := h'
  obtain ⟨u, hu, rfl, f⟩ := exists_of_insert_eq_image ha hz e
  obtain ⟨u', hu', rfl, f'⟩ := exists_of_insert_eq_image hc hz' e'
  obtain ⟨huu, hcopy⟩ := ne_and_isRatCopy_of_completions (by omega) hu ha hc f f' hzz
  rcases erase_pair_unique hP hu hu' huu hcopy hw₁ hw₂ hw hsym with ⟨-, rfl⟩ | ⟨rfl, -⟩
  · exact ⟨c, d, hc, f'.symm⟩
  · exact ⟨a, b, ha, f.symm⟩

-- The step behind `isRatCopy_insert_insert`. Let `w₂ ∈ P`, `A = P \ {w₂}`, `|A \ {e}| ≥ 2`, and
-- let `φ(x) = p x + r` with `p > 0` map `A \ {e}` onto `A \ {w₁}`, with `φ(e) = w₂`. If `X` is the
-- image of `A \ {w₁}` under `g(x) = c x + d` and of `A \ {e}` under `h(x) = c' x + d'`, with
-- `c, c' > 0`, and `insert y X` is the image of `A` under `g`, then adding `h(e)` to
-- `insert y X` gives a copy of `P`, its image under `g`.
private theorem isRatCopy_insert_of_shift {P X : Finset ℚ} {w₁ w₂ e p r c d c' d' y : ℚ}
    (hw₂ : w₂ ∈ P) (hp : 0 < p) (hc : 0 < c) (hc' : 0 < c')
    (hcard : 2 ≤ ((P.erase w₂).erase e).card) (hpe : p * e + r = w₂)
    (hAe : ((P.erase w₂).erase e).image (fun x => p * x + r) = (P.erase w₂).erase w₁)
    (hg : ((P.erase w₂).erase w₁).image (fun x => c * x + d) = X)
    (hh : ((P.erase w₂).erase e).image (fun x => c' * x + d') = X)
    (hy : insert y X = (P.erase w₂).image fun x => c * x + d) :
    IsRatCopy P (insert (c' * e + d') (insert y X)) := by
  have hcomp : ((P.erase w₂).erase e).image (fun x => c * p * x + (c * r + d)) = X := by
    rw [← hg, ← hAe, image_image]
    congr 1
    funext x
    simp only [Function.comp_apply]
    ring
  obtain ⟨hcc, hdd⟩ :=
    affine_eq_of_image_eq _ hcard _ _ _ _ (mul_pos hc hp) hc' (hcomp.trans hh.symm)
  have hx : c' * e + d' = c * w₂ + d := by
    rw [← hcc, ← hdd, ← hpe]
    ring
  refine ⟨c, d, hc, ?_⟩
  rw [hy, hx]
  have himage := image_insert (fun x => c * x + d) w₂ (P.erase w₂)
  rw [insert_erase hw₂] at himage
  exact himage.symm

-- Let `|P| ≥ 5`, let `w₁ ≠ w₂` be in `P`, and let `φ(x) = p x + r` with `p > 0` map `P \ {w₂}`
-- onto `P \ {w₁}`. If `x₁ ≠ x₂` are not in `X` and both `insert x₁ X` and `insert x₂ X` are
-- copies of `P \ {w₂}`, then `insert x₂ (insert x₁ X)` is a copy of `P`.
private theorem isRatCopy_insert_insert {P X : Finset ℚ} (hP : 5 ≤ P.card) {w₁ w₂ p r : ℚ}
    (hw₁ : w₁ ∈ P) (hw₂ : w₂ ∈ P) (hw : w₁ ≠ w₂) (hp : 0 < p)
    (hsym : P.erase w₁ = (P.erase w₂).image fun x => p * x + r) {x₁ x₂ : ℚ}
    (hx : x₁ ≠ x₂) (hx₁ : x₁ ∉ X) (hx₂ : x₂ ∉ X)
    (h₁ : IsRatCopy (P.erase w₂) (insert x₁ X)) (h₂ : IsRatCopy (P.erase w₂) (insert x₂ X)) :
    IsRatCopy P (insert x₂ (insert x₁ X)) := by
  have hAcard : (P.erase w₂).card + 1 = P.card := card_erase_add_one hw₂
  have hw₁A : w₁ ∈ P.erase w₂ := mem_erase.mpr ⟨hw, hw₁⟩
  have hw₂' : w₂ ∈ P.erase w₁ := mem_erase.mpr ⟨hw.symm, hw₂⟩
  obtain ⟨e, he, hpe⟩ := mem_image.mp (hsym ▸ hw₂')
  have hAe : ((P.erase w₂).erase e).image (fun x => p * x + r) = (P.erase w₂).erase w₁ := by
    rw [image_erase (affine_injective p r hp), ← hsym, hpe, erase_right_comm]
  have hcard (t : ℚ) (ht : t ∈ P.erase w₂) : 2 ≤ ((P.erase w₂).erase t).card := by
    rw [card_erase_of_mem ht]
    omega
  have hew : e ≠ w₁ := by
    rintro rfl
    obtain ⟨rfl, rfl⟩ := affine_eq_id_of_image_eq (hcard e he) hp hAe
    rw [hsym] at hw₂'
    simp at hw₂'
  obtain ⟨c₁, d₁, hc₁, e₁⟩ := h₁
  obtain ⟨c₂, d₂, hc₂, e₂⟩ := h₂
  obtain ⟨a₁, ha₁, rfl, f₁⟩ := exists_of_insert_eq_image hc₁ hx₁ e₁
  obtain ⟨a₂, ha₂, rfl, f₂⟩ := exists_of_insert_eq_image hc₂ hx₂ e₂
  obtain ⟨haa, hcopy⟩ := ne_and_isRatCopy_of_completions (by omega) ha₁ hc₁ hc₂ f₁ f₂ hx
  rcases erase_pair_unique (by omega) ha₁ ha₂ haa hcopy hw₁A he hew.symm
      ⟨p, r, hp, hAe.symm⟩ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact isRatCopy_insert_of_shift hw₂ hp hc₁ hc₂ (hcard _ he) hpe hAe f₁ f₂ e₁
  · rw [insert_comm]
    exact isRatCopy_insert_of_shift hw₂ hp hc₂ hc₁ (hcard _ he) hpe hAe f₂ f₁ e₂

/-! ### The game -/

private theorem not_containsCopy_of_card_lt {S M : Finset ℕ} (h : M.card < S.card) :
    ¬ ContainsCopy S M :=
  fun hc => absurd (containsCopy_card_le S M hc) (by omega)

-- If `|R| < |S|`, Maker, holding `R`, wins within one move only by claiming a number outside `R`
-- and `B` that completes a copy of `S`.
private theorem exists_completion_of_makerWinsWithin_one {S R B : Finset ℕ}
    (hR : R.card < S.card) (h : MakerWinsWithin S 1 R B) :
    ∃ z, z ∉ R ∧ z ∉ B ∧ ContainsCopy S (insert z R) := by
  rcases h with h | ⟨z, hzR, hzB, h⟩
  · exact absurd h (not_containsCopy_of_card_lt hR)
  · obtain ⟨y, hyz, hyR, hyB⟩ := legal_response R B z
    exact ⟨z, hzR, hzB, h y hyz hyR hyB⟩

private theorem cast_notMem {M : Finset ℕ} {x : ℕ} (hx : x ∉ M) :
    (x : ℚ) ∉ M.image fun m : ℕ => (m : ℚ) := by
  intro h
  obtain ⟨m, hm, hmx⟩ := mem_image.mp h
  rw [← Nat.cast_injective hmx] at hx
  exact hx hm

-- If `z ∉ R`, `|R| + 1 = |S|` and `insert z R` contains a copy of `S`, then, cast to the
-- rationals, `insert z R` is a copy of `S`.
private theorem isRatCopy_of_completion {S R : Finset ℕ} {z : ℕ} (hz : z ∉ R)
    (hcard : R.card + 1 = S.card) (h : ContainsCopy S (insert z R)) :
    IsRatCopy (S.image fun s : ℕ => (s : ℚ))
      (insert (z : ℚ) (R.image fun m : ℕ => (m : ℚ))) := by
  have hc := containsCopy_ratCopy S (insert z R) h (by rw [card_insert_of_notMem hz]; exact hcard)
  simpa only [image_insert] using hc

-- Breaker's block. Let `|S| ≥ 5`, let `P` be `S` cast to the rationals, and let `P \ {w₁}` be the
-- image of `P \ {w₂}` under `x ↦ p x + r` with `p > 0`, where `w₁ ≠ w₂` are in `P`. If Maker
-- holds `M` with `|M| + 2 = |S|` and Breaker holds `B`, then Breaker can claim a number outside
-- `M` and `B` after which Maker does not win within two moves.
private theorem exists_block {S : Finset ℕ} (hS : 5 ≤ S.card) {w₁ w₂ p r : ℚ}
    (hw₁ : w₁ ∈ S.image fun s : ℕ => (s : ℚ)) (hw₂ : w₂ ∈ S.image fun s : ℕ => (s : ℚ))
    (hw : w₁ ≠ w₂) (hp : 0 < p)
    (hsym : (S.image fun s : ℕ => (s : ℚ)).erase w₁ =
      ((S.image fun s : ℕ => (s : ℚ)).erase w₂).image fun x => p * x + r)
    (M B : Finset ℕ) (hM : M.card + 2 = S.card) :
    ∃ y, y ∉ M ∧ y ∉ B ∧ ¬ MakerWinsWithin S 2 M (insert y B) := by
  classical
  have hQ : (S.image fun s : ℕ => (s : ℚ)).card = S.card :=
    card_image_of_injective _ Nat.cast_injective
  -- `x` is a candidate if Maker's numbers with `x` added have two different completions.
  let cand : ℕ → Prop := fun x => x ∉ M ∧ ∃ z z', z ≠ z' ∧ z ∉ insert x M ∧
    z' ∉ insert x M ∧ ContainsCopy S (insert z (insert x M)) ∧
    ContainsCopy S (insert z' (insert x M))
  have hcandA (x : ℕ) (hx : cand x) : IsRatCopy ((S.image fun s : ℕ => (s : ℚ)).erase w₂)
      (insert (x : ℚ) (M.image fun m : ℕ => (m : ℚ))) := by
    obtain ⟨hxM, z, z', hzz, hz, hz', hc, hc'⟩ := hx
    have hcard : (insert x M).card + 1 = S.card := by
      rw [card_insert_of_notMem hxM]
      omega
    have hzQ := cast_notMem hz
    have hzQ' := cast_notMem hz'
    have hcQ := isRatCopy_of_completion hz hcard hc
    have hcQ' := isRatCopy_of_completion hz' hcard hc'
    rw [image_insert] at hzQ hzQ' hcQ hcQ'
    exact isRatCopy_erase_of_two_completions (by omega) hw₁ hw₂ hw ⟨p, r, hp, hsym⟩
      (fun h => hzz (Nat.cast_injective h)) hzQ hzQ' hcQ hcQ'
  -- Breaker claims a free candidate if there is one, and any free number otherwise.
  have hblock : ∃ y, y ∉ M ∧ y ∉ B ∧ ∀ x, cand x → x ∉ B → cand y := by
    by_cases hc : ∃ x, cand x ∧ x ∉ B
    · obtain ⟨y, hy, hyB⟩ := hc
      exact ⟨y, hy.1, hyB, fun _ _ _ => hy⟩
    · obtain ⟨y, -, hyM, hyB⟩ := legal_response M B 0
      exact ⟨y, hyM, hyB, fun x hx hxB => absurd ⟨x, hx, hxB⟩ hc⟩
  obtain ⟨y, hyM, hyB, hy⟩ := hblock
  refine ⟨y, hyM, hyB, ?_⟩
  rintro (hW | ⟨x, hxM, hxB, hW⟩)
  · exact not_containsCopy_of_card_lt (by omega) hW
  have hRcard : (insert x M).card + 1 = S.card := by
    rw [card_insert_of_notMem hxM]
    omega
  -- Breaker answers Maker's move `x` by claiming a free completion, if there is one.
  by_cases hz : ∃ z, z ∉ insert x M ∧ z ∉ insert y B ∧ ContainsCopy S (insert z (insert x M))
  · obtain ⟨z₀, hz₀R, hz₀B, hz₀⟩ := hz
    have hz₀x : z₀ ≠ x := fun h => hz₀R (by rw [h]; exact mem_insert_self x M)
    have hz₀M : z₀ ∉ M := fun h => hz₀R (mem_insert_of_mem h)
    obtain ⟨z, hzR, hzB, hzc⟩ :=
      exists_completion_of_makerWinsWithin_one (by omega) (hW z₀ hz₀x hz₀M hz₀B)
    have hzz₀ : z ≠ z₀ := fun h => hzB (by rw [h]; exact mem_insert_self z₀ _)
    have hzy : z ≠ y := fun h => hzB (mem_insert_of_mem (by rw [h]; exact mem_insert_self y B))
    have hz₀y : z₀ ≠ y := fun h => hz₀B (by rw [h]; exact mem_insert_self y B)
    have hxy : x ≠ y := fun h => hxB (by rw [h]; exact mem_insert_self y B)
    -- Then `x` is a candidate, so Breaker's first block `y` is one too.
    have hcx : cand x := ⟨hxM, z, z₀, hzz₀, hzR, hz₀R, hzc, hz₀⟩
    have hcy : cand y := hy x hcx (fun h => hxB (mem_insert_of_mem h))
    -- So `y` is a third completion of Maker's numbers.
    have hK := isRatCopy_insert_insert (by omega) hw₁ hw₂ hw hp hsym
      (fun h => hxy (Nat.cast_injective h)) (cast_notMem hxM) (cast_notMem hyM)
      (hcandA x hcx) (hcandA y hcy)
    have hzQ := cast_notMem hzR
    have hz₀Q := cast_notMem hz₀R
    have hyR : y ∉ insert x M := by
      rw [mem_insert, not_or]
      exact ⟨hxy.symm, hyM⟩
    have hyQ := cast_notMem hyR
    have hcQ := isRatCopy_of_completion hzR hRcard hzc
    have hc₀Q := isRatCopy_of_completion hz₀R hRcard hz₀
    rw [image_insert] at hzQ hz₀Q hyQ hcQ hc₀Q
    exact not_three_completions (by omega) (fun h => hzz₀ (Nat.cast_injective h))
      (fun h => hzy (Nat.cast_injective h)) (fun h => hz₀y (Nat.cast_injective h))
      hzQ hz₀Q hyQ hcQ hc₀Q hK
  · obtain ⟨y', hy'x, hy'M, hy'B⟩ := legal_response M (insert y B) x
    obtain ⟨z, hzR, hzB, hzc⟩ :=
      exists_completion_of_makerWinsWithin_one (by omega) (hW y' hy'x hy'M hy'B)
    exact hz ⟨z, hzR, fun h => hzB (mem_insert_of_mem h), hzc⟩

-- Under the hypotheses of `exists_block`, if `k ≥ 3`, Maker holding `M` with `|M| + k = |S|`
-- does not win within `k` moves, whatever Breaker holds.
private theorem not_makerWinsWithin_of_three_le {S : Finset ℕ} (hS : 5 ≤ S.card)
    {w₁ w₂ p r : ℚ} (hw₁ : w₁ ∈ S.image fun s : ℕ => (s : ℚ))
    (hw₂ : w₂ ∈ S.image fun s : ℕ => (s : ℚ)) (hw : w₁ ≠ w₂) (hp : 0 < p)
    (hsym : (S.image fun s : ℕ => (s : ℚ)).erase w₁ =
      ((S.image fun s : ℕ => (s : ℚ)).erase w₂).image fun x => p * x + r)
    (k : ℕ) (hk : 3 ≤ k) :
    ∀ M B : Finset ℕ, M.card + k = S.card → ¬ MakerWinsWithin S k M B := by
  induction k, hk using Nat.le_induction with
  | base =>
    rintro M B hM (hW | ⟨x, hxM, hxB, hW⟩)
    · exact not_containsCopy_of_card_lt (by omega) hW
    · obtain ⟨y, hyM, hyB, hy⟩ := exists_block hS hw₁ hw₂ hw hp hsym (insert x M) B
        (by rw [card_insert_of_notMem hxM]; omega)
      exact hy (hW y (fun h => hyM (by rw [h]; exact mem_insert_self x M))
        (fun h => hyM (mem_insert_of_mem h)) hyB)
  | succ k hk ih =>
    rintro M B hM (hW | ⟨x, hxM, hxB, hW⟩)
    · exact not_containsCopy_of_card_lt (by omega) hW
    · obtain ⟨y, hyx, hyM, hyB⟩ := legal_response M B x
      exact ih (insert x M) (insert y B) (by rw [card_insert_of_notMem hxM]; omega)
        (hW y hyx hyM hyB)

/-- **Maker cannot win the $S$-game in $|S|$ moves when $|S| \ge 5$.** If $S$ is a finite
set of natural numbers with $|S| \ge 5$, then, starting from the position where no number has
been claimed, Maker does not win the $S$-game within $|S|$ moves.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Theorem 5
(`integers-2026-A40-thm-5`). -/
public theorem not_makerWinsWithin_card_of_five_le (S : Finset ℕ)
    (hS : 5 ≤ S.card) :
    ¬ MakerWinsWithin S S.card ∅ ∅ := by
  intro h
  obtain ⟨i, j, hij, p, r, hp, hsym⟩ := isSymmetric_of_makerWinsWithin_card S (by omega) h
  have hw : (S.image fun s : ℕ => (s : ℚ)).orderEmbOfFin rfl i ≠
      (S.image fun s : ℕ => (s : ℚ)).orderEmbOfFin rfl j :=
    fun he => (ne_of_lt hij) ((orderEmbOfFin _ rfl).injective he)
  exact not_makerWinsWithin_of_three_le hS (orderEmbOfFin_mem _ rfl i)
    (orderEmbOfFin_mem _ rfl j) hw hp hsym S.card (by omega) ∅ ∅ (by simp) h

end MetaMathlibExt.FastVanDerWaerdenGame
