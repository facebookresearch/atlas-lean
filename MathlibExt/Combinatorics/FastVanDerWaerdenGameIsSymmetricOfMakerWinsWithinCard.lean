/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.HalesJewett
public import MathlibExt.GameTheory.FastVanDerWaerdenGame
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Symmetry and the Hales–Jewett bound in the fast van der Waerden game

The winning condition and bounded Maker strategies concern homothetic copies of a finite set of
natural numbers. For a target of at least two elements, a win in as many moves as the target has
elements forces symmetry. If every two-coloring of the words of length `N` over the target has a
monochromatic combinatorial line, Maker can win in at most half the number of words, rounded up.
The latter proof uses strategy stealing on a finite board of base expansions of the words.

## References

* Hannah Alpert, Liam Barham, Brian Freidin, Ian Tan, and Alexandra Weiner,
  *Fast Winning Strategies in a Generalized van der Waerden Game*, INTEGERS 26 (2026),
  Article A40, pp. 1–17, Lemma 1 and Theorems 3–4 (p. 4 for Theorems 3–4).
* József Beck, *On two theorems of positional games*, Periodica Mathematica Hungarica 78
  (2019), pp. 1–30, Theorem A (strategy stealing).
* Ronald L. Graham, Bruce L. Rothschild, and Joel H. Spencer, *Ramsey Theory*, 2nd ed.,
  Wiley, 1990, which Alpert et al. (§4) credit as a precursor of the Hales–Jewett argument.
-/

set_option autoImplicit false

namespace MetaMathlibExt.FastVanDerWaerdenGame

open Finset

@[expose] public section

/-- **Containing a homothetic copy.** Let $S$ and $M$ be finite sets of natural numbers. $M$
contains a homothetic copy of $S$ if there are a natural number $a > 0$ and an integer $b$ such
that $as + b \in M$ for every $s \in S$, that is, $aS + b \subseteq M$. This is Maker's winning
condition.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Section 1. -/
def ContainsCopy (S M : Finset ℕ) : Prop :=
  ∃ a : ℕ, 0 < a ∧ ∃ b : ℤ, ∀ s ∈ S, ∃ m ∈ M, (m : ℤ) = a * s + b

/-- **Maker wins within $p$ moves.** Let $S$ be a finite set of natural numbers. In the
$S$-game, Maker and Breaker alternately claim unclaimed natural numbers, and Maker wins once the
numbers Maker has claimed contain a copy $aS + b = \{as + b : s \in S\}$ of $S$, where $a$ is a
positive integer and $b$ is an integer. Let $M$ and $B$ be finite sets of natural numbers
(claimed by Maker and by Breaker) and $p$ a natural number, with Maker to move. Maker wins
within $p$ moves if $M$ already contains such a copy of $S$, or if $p \ge 1$ and there is a
number $x \notin M \cup B$ such that for every number $y \ne x$ with $y \notin M \cup B$, Maker
wins within $p - 1$ moves from the position where Maker has claimed $M \cup \{x\}$ and Breaker
has claimed $B \cup \{y\}$.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Sections 1
and 5 (`p`-move strategy). -/
def MakerWinsWithin (S : Finset ℕ) : ℕ → Finset ℕ → Finset ℕ → Prop
  | 0, M, _ => ContainsCopy S M
  | p + 1, M, B => ContainsCopy S M ∨
      ∃ x : ℕ, x ∉ M ∧ x ∉ B ∧
        ∀ y : ℕ, y ≠ x → y ∉ M → y ∉ B → MakerWinsWithin S p (insert x M) (insert y B)

/-- **Symmetric sets of rationals.** A finite set $S$ of rational numbers is symmetric if it is
symmetric of some type $(i, j)$ with $i, j < |S|$.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40,
Definition 2. -/
def IsSymmetric (S : Finset ℚ) : Prop :=
  ∃ i j : Fin S.card, IsSymmetricOfType S i j

end

private theorem affine_injective (a b : ℚ) (ha : 0 < a) :
    Function.Injective (fun x : ℚ => a * x + b) := by
  intro x y h
  exact (mul_left_cancel₀ ha.ne' (add_right_cancel h))

private theorem containsCopy_subset (S M : Finset ℕ) (h : ContainsCopy S M) :
    ∃ a b : ℚ, 0 < a ∧
      (S.image fun s : ℕ => (s : ℚ)).image (fun x => a * x + b) ⊆
        M.image (fun m : ℕ => (m : ℚ)) := by
  obtain ⟨a, ha, b, h⟩ := h
  refine ⟨a, b, by exact_mod_cast ha, ?_⟩
  intro x hx
  obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hq
  obtain ⟨m, hm, he⟩ := h s hs
  exact mem_image.mpr ⟨m, hm, by exact_mod_cast he⟩

private theorem containsCopy_card_le (S M : Finset ℕ) (h : ContainsCopy S M) :
    S.card ≤ M.card := by
  obtain ⟨a, b, ha, hs⟩ := containsCopy_subset S M h
  have hc := card_le_card hs
  simpa only [card_image_of_injective _ (affine_injective a b ha),
    card_image_of_injective _ Nat.cast_injective] using hc

private theorem containsCopy_ratCopy (S M : Finset ℕ) (h : ContainsCopy S M)
    (hc : M.card = S.card) :
    IsRatCopy (S.image fun s : ℕ => (s : ℚ)) (M.image fun m : ℕ => (m : ℚ)) := by
  obtain ⟨a, b, ha, hs⟩ := containsCopy_subset S M h
  refine ⟨a, b, ha, (eq_of_subset_of_card_le hs ?_).symm⟩
  simp only [card_image_of_injective _ (affine_injective a b ha),
    card_image_of_injective _ Nat.cast_injective, hc, le_refl]

private theorem legal_response (M B : Finset ℕ) (x : ℕ) :
    ∃ y : ℕ, y ≠ x ∧ y ∉ M ∧ y ∉ B := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (insert x (M ∪ B))
  refine ⟨y, ?_⟩
  simpa only [mem_insert, mem_union, not_or] using hy

private theorem one_move_completion (S M B : Finset ℕ) (hc : M.card + 1 = S.card)
    (h : MakerWinsWithin S 1 M B) :
    ∃ x : ℕ, x ∉ M ∧ x ∉ B ∧ ContainsCopy S (insert x M) := by
  rcases h with h | ⟨x, hxM, hxB, h⟩
  · have := containsCopy_card_le S M h
    omega
  · obtain ⟨y, hyx, hyM, hyB⟩ := legal_response M B x
    exact ⟨x, hxM, hxB, h y hyx hyM hyB⟩

private theorem two_completions (S : Finset ℕ) (p : ℕ) (M B : Finset ℕ)
    (hc : M.card + (p + 2) = S.card) (h : MakerWinsWithin S (p + 2) M B) :
    ∃ T : Finset ℕ, ∃ x y : ℕ, T.card + 1 = S.card ∧ x ∉ T ∧ y ∉ T ∧ x ≠ y ∧
      ContainsCopy S (insert x T) ∧ ContainsCopy S (insert y T) := by
  induction p generalizing M B with
  | zero =>
    rcases h with h | ⟨z, hzM, hzB, h⟩
    · have := containsCopy_card_le S M h
      omega
    · have hT : (insert z M).card + 1 = S.card := by
        rw [card_insert_of_notMem hzM]
        omega
      obtain ⟨b, hbz, hbM, hbB⟩ := legal_response M B z
      obtain ⟨x, hxT, hxB, hx⟩ :=
        one_move_completion S (insert z M) (insert b B) hT (h b hbz hbM hbB)
      have hxT' : x ≠ z ∧ x ∉ M := by simpa only [mem_insert, not_or] using hxT
      have hxB' : x ≠ b ∧ x ∉ B := by simpa only [mem_insert, not_or] using hxB
      obtain ⟨y, hyT, hyB, hy⟩ :=
        one_move_completion S (insert z M) (insert x B) hT (h x hxT'.1 hxT'.2 hxB'.2)
      have hyB' : y ≠ x ∧ y ∉ B := by simpa only [mem_insert, not_or] using hyB
      exact ⟨insert z M, x, y, hT, hxT, hyT, hyB'.1.symm, hx, hy⟩
  | succ p ih =>
    rcases h with h | ⟨x, hxM, hxB, h⟩
    · have := containsCopy_card_le S M h
      omega
    · obtain ⟨y, hyx, hyM, hyB⟩ := legal_response M B x
      apply ih (insert x M) (insert y B) _ (h y hyx hyM hyB)
      rw [card_insert_of_notMem hxM]
      omega

private theorem affine_eq_of_image_eq (A : Finset ℚ) (hA : 2 ≤ A.card)
    (a b c d : ℚ) (ha : 0 < a) (hc : 0 < c)
    (he : A.image (fun x => a * x + b) = A.image (fun x => c * x + d)) :
    a = c ∧ b = d := by
  have hcard : (A.image (fun x => a * x + b)).card = A.card :=
    card_image_of_injective A (affine_injective a b ha)
  have hf := orderEmbOfFin_unique hcard
    (fun i => mem_image.mpr ⟨_, A.orderEmbOfFin_mem rfl i, rfl⟩)
    (show StrictMono (fun i : Fin A.card => a * A.orderEmbOfFin rfl i + b) from
      fun i j hij => (add_lt_add_iff_right b).2
        (mul_lt_mul_of_pos_left ((A.orderEmbOfFin rfl).strictMono hij) ha))
  have hg := orderEmbOfFin_unique hcard
    (fun i => by
      rw [he]
      exact mem_image.mpr ⟨_, A.orderEmbOfFin_mem rfl i, rfl⟩)
    (show StrictMono (fun i : Fin A.card => c * A.orderEmbOfFin rfl i + d) from
      fun i j hij => (add_lt_add_iff_right d).2
        (mul_lt_mul_of_pos_left ((A.orderEmbOfFin rfl).strictMono hij) hc))
  have h0 := congrFun (hf.trans hg.symm) ⟨0, by omega⟩
  have h1 := congrFun (hf.trans hg.symm) ⟨1, by omega⟩
  have h01 := (A.orderEmbOfFin rfl).strictMono
    (show (⟨0, by omega⟩ : Fin A.card) < ⟨1, by omega⟩ from Nat.zero_lt_one)
  have hz : (a - c) * (A.orderEmbOfFin rfl ⟨1, by omega⟩ -
      A.orderEmbOfFin rfl ⟨0, by omega⟩) = 0 := by
    nlinarith only [h0, h1]
  have hac := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr h01.ne'))
  exact ⟨hac, by simpa only [hac, add_right_inj] using h0⟩

private theorem ratCopy_of_equal_images (A B : Finset ℚ) (a b c d : ℚ)
    (ha : 0 < a) (hc : 0 < c)
    (he : A.image (fun x => a * x + b) = B.image (fun x => c * x + d)) :
    IsRatCopy A B := by
  refine ⟨a / c, (b - d) / c, div_pos ha hc, ?_⟩
  have hleft : (A.image (fun x => a * x + b)).image (fun x => (x - d) / c) =
      A.image (fun x => a / c * x + (b - d) / c) := by
    rw [image_image]
    congr 1
    funext x
    dsimp only [Function.comp_apply]
    field_simp
    ring
  have hright : (B.image (fun x => c * x + d)).image (fun x => (x - d) / c) = B := by
    rw [image_image]
    have hid : (fun x : ℚ => (c * x + d - d) / c) = id := by
      funext x
      dsimp only [id_eq]
      field_simp
      ring
    change B.image (fun x => (c * x + d - d) / c) = B
    rw [hid, image_id]
  exact hright.symm.trans ((congrArg (fun T : Finset ℚ => T.image
    (fun x => (x - d) / c)) he).symm.trans hleft)

private theorem symmetric_of_erasure_images (Q T : Finset ℚ) (u v : ℚ)
    (hu : u ∈ Q) (hv : v ∈ Q) (huv : u ≠ v) (a b c d : ℚ)
    (ha : 0 < a) (hc : 0 < c)
    (hf : (Q.erase u).image (fun x => a * x + b) = T)
    (hg : (Q.erase v).image (fun x => c * x + d) = T) : IsSymmetric Q := by
  let i := (Q.orderIsoOfFin rfl).symm ⟨u, hu⟩
  let j := (Q.orderIsoOfFin rfl).symm ⟨v, hv⟩
  have hi : Q.orderEmbOfFin rfl i = u := by
    exact congrArg Subtype.val ((Q.orderIsoOfFin rfl).apply_symm_apply ⟨u, hu⟩)
  have hj : Q.orderEmbOfFin rfl j = v := by
    exact congrArg Subtype.val ((Q.orderIsoOfFin rfl).apply_symm_apply ⟨v, hv⟩)
  have hij : i ≠ j := by
    intro h
    exact huv (hi.symm.trans ((congrArg (Q.orderEmbOfFin rfl) h).trans hj))
  rcases lt_or_gt_of_ne hij with hij | hji
  · refine ⟨i, j, hij, ?_⟩
    rw [hi, hj]
    exact ratCopy_of_equal_images _ _ c d a b hc ha (hg.trans hf.symm)
  · refine ⟨j, i, hji, ?_⟩
    rw [hi, hj]
    exact ratCopy_of_equal_images _ _ a b c d ha hc (hf.trans hg.symm)

private theorem symmetric_of_card_two (Q : Finset ℚ) (hQ : Q.card = 2) : IsSymmetric Q := by
  obtain ⟨u, v, huv, rfl⟩ := card_eq_two.mp hQ
  apply symmetric_of_erasure_images {u, v} {0} u v (by simp) (by simp) huv
    1 (-v) 1 (-u) zero_lt_one zero_lt_one
  · simp [huv]
  · rw [erase_insert_of_ne huv]
    simp

private theorem symmetric_of_two_copies (Q T : Finset ℚ) (hQ : 2 ≤ Q.card)
    (x y : ℚ) (hx : x ∉ T) (hy : y ∉ T) (hxy : x ≠ y)
    (hf : IsRatCopy Q (insert x T)) (hg : IsRatCopy Q (insert y T)) : IsSymmetric Q := by
  by_cases htwo : Q.card = 2
  · exact symmetric_of_card_two Q htwo
  obtain ⟨a, b, ha, hf⟩ := hf
  obtain ⟨c, d, hc, hg⟩ := hg
  obtain ⟨u, hu, hux⟩ := mem_image.mp (hf ▸ mem_insert_self x T)
  obtain ⟨v, hv, hvy⟩ := mem_image.mp (hg ▸ mem_insert_self y T)
  have hFu : (Q.erase u).image (fun z => a * z + b) = T := by
    rw [image_erase (affine_injective a b ha), ← hf, hux, erase_insert hx]
  have hGv : (Q.erase v).image (fun z => c * z + d) = T := by
    rw [image_erase (affine_injective c d hc), ← hg, hvy, erase_insert hy]
  have huv : u ≠ v := by
    intro huv
    subst v
    have hcard : 2 ≤ (Q.erase u).card := by
      rw [card_erase_of_mem hu]
      omega
    obtain ⟨rfl, rfl⟩ := affine_eq_of_image_eq (Q.erase u) hcard a b c d ha hc
      (hFu.trans hGv.symm)
    exact hxy (hux.symm.trans hvy)
  exact symmetric_of_erasure_images Q T u v hu hv huv a b c d ha hc hFu hGv

/-- **A fast Maker win forces symmetry.** Let $S$ be a finite set of natural numbers with at
least two elements. If Maker, moving first with no numbers claimed, can force a win in the
game on $S$ within $|S|$ selections, then $S$, viewed as a set of rational numbers, is
symmetric.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Lemma 1
(`integers-2026-A40-lem-1`). -/
public theorem isSymmetric_of_makerWinsWithin_card (S : Finset ℕ)
    (hS : 2 ≤ S.card) (h : MakerWinsWithin S S.card ∅ ∅) :
    IsSymmetric (S.image fun s : ℕ => (s : ℚ)) := by
  have hp : S.card - 2 + 2 = S.card := by omega
  obtain ⟨T, x, y, hT, hx, hy, hxy, hf, hg⟩ :=
    two_completions S (S.card - 2) ∅ ∅ (by simpa only [card_empty, zero_add] using hp)
      (by simpa only [hp] using h)
  have hxQ : (x : ℚ) ∉ T.image (fun s : ℕ => (s : ℚ)) := by
    rintro hx'
    obtain ⟨z, hz, hzx⟩ := mem_image.mp hx'
    exact hx ((Nat.cast_injective hzx) ▸ hz)
  have hyQ : (y : ℚ) ∉ T.image (fun s : ℕ => (s : ℚ)) := by
    rintro hy'
    obtain ⟨z, hz, hzy⟩ := mem_image.mp hy'
    exact hy ((Nat.cast_injective hzy) ▸ hz)
  apply symmetric_of_two_copies _ (T.image fun s : ℕ => (s : ℚ))
    (by simpa only [card_image_of_injective _ Nat.cast_injective] using hS)
    x y hxQ hyQ (fun he => hxy (Nat.cast_injective he))
  · simpa only [image_insert] using
      containsCopy_ratCopy S (insert x T) hf (by rw [card_insert_of_notMem hx]; exact hT)
  · simpa only [image_insert] using
      containsCopy_ratCopy S (insert y T) hg (by rw [card_insert_of_notMem hy]; exact hT)

private theorem copy_mono {S M M' : Finset ℕ} (h : ContainsCopy S M) (hsub : M ⊆ M') :
    ContainsCopy S M' := by
  obtain ⟨a, ha, b, hab⟩ := h
  exact ⟨a, ha, b, fun s hs ↦ let ⟨m, hm, he⟩ := hab s hs; ⟨m, hsub hm, he⟩⟩

-- The bool indicates whether the player whose stones are `M` moves next.
-- Opposing stones only matter through the set `F` of free sites.
private inductive BoardWin (S : Finset ℕ) : Bool → Finset ℕ → Finset ℕ → Prop
  | won {turn F M} : ContainsCopy S M → BoardWin S turn F M
  | claim {F M x} : x ∈ F → BoardWin S false (F.erase x) (insert x M) → BoardWin S true F M
  | reply {F M} : F.Nonempty → (∀ x ∈ F, BoardWin S true (F.erase x) M) → BoardWin S false F M

private theorem BoardWin.copy_of_empty {S M : Finset ℕ} {turn : Bool}
    (h : BoardWin S turn ∅ M) : ContainsCopy S M := by
  cases h with
  | won h => exact h
  | claim hx _ => simp at hx
  | reply hF _ => simp at hF

-- Putting a single extra stone on a free site cannot spoil a strategy. If the
-- simulated move calls for that very site, claim any free site as the new extra stone.
private theorem BoardWin.claimExtra {S F M : Finset ℕ} {turn : Bool}
    (h : BoardWin S turn F M) : ∀ {a}, a ∈ F → BoardWin S turn (F.erase a) (insert a M) := by
  induction h with
  | won h =>
    intro a _
    exact .won (copy_mono h (subset_insert _ _))
  | @claim F M x hx h ih =>
    intro a ha
    by_cases hax : a = x
    · subst a
      rcases (F.erase x).eq_empty_or_nonempty with hempty | ⟨b, hb⟩
      · rw [hempty] at h
        exact .won h.copy_of_empty
      · exact .claim hb (ih hb)
    · refine .claim (mem_erase.mpr ⟨Ne.symm hax, hx⟩) ?_
      rw [erase_right_comm, insert_comm x a]
      exact ih (mem_erase.mpr ⟨hax, ha⟩)
  | @reply F M hF h ih =>
    intro a ha
    rcases (F.erase a).eq_empty_or_nonempty with hempty | hne
    · have hw := h a ha
      rw [hempty] at hw
      exact .won (copy_mono hw.copy_of_empty (subset_insert _ _))
    · refine .reply hne fun x hx ↦ ?_
      obtain ⟨hxa, hxF⟩ := mem_erase.mp hx
      simpa only [erase_right_comm] using ih x hxF (mem_erase.mpr ⟨hxa.symm, ha⟩)

-- With no draw on a filled board, one of the two roles can force a copy.
private theorem boardWin_or_boardWin {S D : Finset ℕ}
    (hD : ∀ M B, D ⊆ M ∪ B → ContainsCopy S M ∨ ContainsCopy S B)
    (F M B : Finset ℕ) (hcover : D ⊆ F ∪ (M ∪ B)) :
    BoardWin S true F M ∨ BoardWin S false F B := by
  classical
  refine F.strongInductionOn (p := fun F ↦ ∀ M B, D ⊆ F ∪ (M ∪ B) →
    BoardWin S true F M ∨ BoardWin S false F B) ?_ M B hcover
  intro F ih M B hcover
  rcases F.eq_empty_or_nonempty with rfl | hF
  · exact (hD M B (by simpa using hcover)).imp BoardWin.won BoardWin.won
  by_cases hplay : ∃ x ∈ F, BoardWin S false (F.erase x) (insert x M)
  · obtain ⟨x, hx, hw⟩ := hplay
    exact Or.inl (.claim hx hw)
  · refine Or.inr (.reply hF fun x hx ↦ ?_)
    have hcover' : D ⊆ F.erase x ∪ (B ∪ insert x M) := by
      rwa [union_insert, union_insert, ← insert_union, insert_erase hx, union_comm B M]
    exact (ih _ (erase_ssubset hx) B (insert x M) hcover').resolve_right
      (fun hw ↦ hplay ⟨x, hx, hw⟩)

private theorem boardWin_first {S D : Finset ℕ}
    (hD : ∀ M B, D ⊆ M ∪ B → ContainsCopy S M ∨ ContainsCopy S B) :
    BoardWin S true D ∅ := by
  rcases boardWin_or_boardWin hD D ∅ ∅ (by simp) with h | h
  · exact h
  cases h with
  | won h => exact .won h
  | reply hD h =>
    obtain ⟨a, ha⟩ := hD
    refine .claim ha ?_
    rcases (D.erase a).eq_empty_or_nonempty with hempty | hne
    · have hw := h a ha
      rw [hempty] at hw
      exact .won (copy_mono hw.copy_of_empty (subset_insert _ _))
    · refine .reply hne fun x hx ↦ ?_
      obtain ⟨hxa, hxD⟩ := mem_erase.mp hx
      simpa only [erase_right_comm] using (h x hxD).claimExtra (mem_erase.mpr ⟨hxa.symm, ha⟩)

-- Replace an off-board reply by any unused board site. Each nonterminal round uses
-- two sites of `F`; a successful strategy can end after a lone final Maker move.
private theorem BoardWin.toMakerWinsWithin {S : Finset ℕ} {p : ℕ} {F M B : Finset ℕ}
    (h : BoardWin S true F M) (hfree : Disjoint F (M ∪ B)) (hbudget : F.card ≤ 2 * p) :
    MakerWinsWithin S p M B := by
  induction p generalizing F M B with
  | zero =>
    have hempty : F = ∅ := card_eq_zero.mp (by omega)
    subst F
    exact h.copy_of_empty
  | succ p ih =>
    cases h with
    | won h => exact Or.inl h
    | @claim _ _ x hx h =>
      have hxMB := disjoint_left.mp hfree hx
      refine Or.inr ⟨x, fun hm ↦ hxMB (mem_union_left _ hm),
        fun hb ↦ hxMB (mem_union_right _ hb), fun y hyx hym hyb ↦ ?_⟩
      cases h with
      | won h => cases p with
        | zero => exact h
        | succ p => exact Or.inl h
      | reply hF h =>
        obtain ⟨z, hz, hyz⟩ : ∃ z ∈ F.erase x, y ∈ F.erase x → y = z := by
          by_cases hy : y ∈ F.erase x
          · exact ⟨y, hy, fun _ ↦ rfl⟩
          · obtain ⟨z, hz⟩ := hF
            exact ⟨z, hz, fun hm ↦ (hy hm).elim⟩
        apply ih (h z hz)
        · refine disjoint_left.mpr fun w hw hwMB ↦ ?_
          obtain ⟨hwz, hw⟩ := mem_erase.mp hw
          obtain ⟨hwx, hw⟩ := mem_erase.mp hw
          have hwMB' := disjoint_left.mp hfree hw
          rcases mem_union.mp hwMB with hm | hb
          · exact (mem_insert.mp hm).elim hwx (fun hm ↦ hwMB' (mem_union_left _ hm))
          · refine (mem_insert.mp hb).elim (fun hwy ↦ hwz ?_) (fun hb ↦ ?_)
            · exact hwy.trans (hyz (hwy ▸ mem_erase.mpr ⟨hwx, hw⟩))
            · exact hwMB' (mem_union_right _ hb)
        · rw [card_erase_of_mem hz, card_erase_of_mem hx]
          omega

/-- **Maker wins from a finite board with no draw.** Suppose that whenever `M` and `B`
together cover a finite board `D` of natural numbers, at least one contains a homothetic copy
of the finite target `S`. Then Maker wins the `S`-game from empty claims in at most
`⌈D.card / 2⌉` moves, even when Breaker can play outside `D`. -/
public theorem makerWinsWithin_of_no_draw (S D : Finset ℕ)
    (hD : ∀ M B, D ⊆ M ∪ B → ContainsCopy S M ∨ ContainsCopy S B) :
    MakerWinsWithin S ((D.card + 1) / 2) ∅ ∅ :=
  (boardWin_first hD).toMakerWinsWithin (by simp) (by omega)

/-- **A positive affine image witnesses a copy.** If the image of a finite set `S` under
`s ↦ a * s + b` with natural scale `a > 0` and integer offset `b` is contained in a finite
set `M` of natural numbers (viewed as integers), then `M` contains a copy of `S`. -/
public theorem containsCopy_of_image_subset {S M : Finset ℕ} {a : ℕ} {b : ℤ}
    (ha : 0 < a)
    (h : S.image (fun s : ℕ ↦ (a : ℤ) * s + b) ⊆ M.image (fun m : ℕ ↦ (m : ℤ))) :
    ContainsCopy S M := by
  refine ⟨a, ha, b, fun s hs ↦ ?_⟩
  exact mem_image.mp (h (mem_image.mpr ⟨s, hs, rfl⟩))

private def wordCode {S : Finset ℕ} {N : ℕ} (base : ℕ) (w : Fin N → S) : ℕ :=
  Nat.ofDigits base (List.ofFn fun i ↦ (w i : ℕ))

private theorem wordCode_injective {S : Finset ℕ} {N base : ℕ} (hbase : 1 < base)
    (hdigits : ∀ s ∈ S, s < base) : Function.Injective (wordCode (S := S) (N := N) base) := by
  intro v w h
  have valid (u : Fin N → S) :
      (List.ofFn (fun i ↦ (u i : ℕ))) ∈ {L : List ℕ | L.length = N ∧ ∀ x ∈ L, x < base} := by
    refine ⟨List.length_ofFn, ?_⟩
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact hdigits _ (u i).property
  have h' := List.ofFn_injective (Nat.injOn_ofDigits hbase N (valid v) (valid w) h)
  exact funext fun i ↦ Subtype.ext (congrFun h' i)

private theorem wordCode_eq_sum {S : Finset ℕ} {N : ℕ} (base : ℕ) (w : Fin N → S) :
    wordCode base w = ∑ i, (w i : ℕ) * base ^ (i : ℕ) := by
  rw [wordCode, Nat.ofDigits_eq_sum_mapIdx, ← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

private theorem line_wordCode_affine {S : Finset ℕ} {N base : ℕ} (hbase : 0 < base)
    (l : Combinatorics.Line S (Fin N)) :
    ∃ a b : ℕ, 0 < a ∧ ∀ s : S, wordCode base (l s) = a * s + b := by
  let weight (i : Fin N) : ℕ := if l.idxFun i = none then base ^ (i : ℕ) else 0
  let fixed (i : Fin N) : ℕ := ((l.idxFun i).map Subtype.val).getD 0 * base ^ (i : ℕ)
  refine ⟨∑ i, weight i, ∑ i, fixed i, ?_, fun s ↦ ?_⟩
  · obtain ⟨i, hi⟩ := l.proper
    exact Finset.sum_pos' (fun j _ ↦ Nat.zero_le (weight j))
      ⟨i, mem_univ _, by simpa [weight, hi] using pow_pos hbase (i : ℕ)⟩
  · rw [wordCode_eq_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    cases hi : l.idxFun i <;> simp [weight, fixed, hi, mul_comm]

private theorem line_board_copy {S T : Finset ℕ} {N base : ℕ} (hbase : 0 < base)
    (l : Combinatorics.Line S (Fin N)) (h : ∀ s : S, wordCode base (l s) ∈ T) :
    ContainsCopy S T := by
  obtain ⟨a, b, ha, he⟩ := line_wordCode_affine hbase l
  refine containsCopy_of_image_subset (b := (b : ℤ)) ha ?_
  intro z hz
  obtain ⟨s, hs, rfl⟩ := mem_image.mp hz
  exact mem_image.mpr ⟨_, h ⟨s, hs⟩, by exact_mod_cast he ⟨s, hs⟩⟩

private theorem line_board_no_draw {S : Finset ℕ} {N base : ℕ} (hbase : 0 < base)
    (hN : ∀ C : (Fin N → S) → Bool, ∃ l : Combinatorics.Line S (Fin N), l.IsMono C)
    (M B : Finset ℕ) (hcover : univ.image (wordCode (S := S) (N := N) base) ⊆ M ∪ B) :
    ContainsCopy S M ∨ ContainsCopy S B := by
  obtain ⟨l, c, hc⟩ := hN (fun w ↦ decide (wordCode base w ∈ M))
  cases c with
  | false =>
    refine Or.inr (line_board_copy hbase l fun s ↦ ?_)
    have hm := decide_eq_false_iff_not.mp (hc s)
    exact (mem_union.mp (hcover (mem_image.mpr ⟨l s, mem_univ _, rfl⟩))).resolve_left hm
  | true => exact Or.inl (line_board_copy hbase l fun s ↦ of_decide_eq_true (hc s))

/-- **Hales–Jewett bound for the $S$-game.** Let $S$ be a finite set of natural numbers with
$|S| = n$, and let $N$ be a natural number such that every 2-coloring of $S^N$ has a
monochromatic combinatorial line. Then, starting from the position where no number has been
claimed, Maker wins the $S$-game within $\lceil n^N / 2 \rceil$ moves.

Source: Alpert, Barham, Freidin, Tan, and Weiner, *Fast Winning Strategies in a
Generalized van der Waerden Game*, INTEGERS 26 (2026), Article A40, Theorem 4
(`integers-2026-A40-thm-4`). -/
public theorem makerWinsWithin_of_halesJewett (S : Finset ℕ) (N : ℕ)
    (hN : ∀ C : (Fin N → S) → Bool, ∃ l : Combinatorics.Line S (Fin N), l.IsMono C) :
    MakerWinsWithin S ((S.card ^ N + 1) / 2) ∅ ∅ := by
  classical
  let base := S.sup id + 2
  have hbase : 1 < base := by dsimp [base]; omega
  have hdigit (s : ℕ) (hs : s ∈ S) : s < base := by
    have hle : s ≤ S.sup id := le_sup (f := id) hs
    dsimp [base]
    omega
  let D := univ.image (wordCode (S := S) (N := N) base)
  have hcard : D.card = S.card ^ N := by
    rw [show D = univ.image (wordCode base) from rfl,
      card_image_of_injective _ (wordCode_injective hbase hdigit), card_univ, Fintype.card_fun,
      Fintype.card_coe, Fintype.card_fin]
  rw [← hcard]
  exact makerWinsWithin_of_no_draw S D (line_board_no_draw (by omega) hN)

end MetaMathlibExt.FastVanDerWaerdenGame
