/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-!
# The planted integer subset-sum map

Keep the public weight vector and append the sum selected by a secret subset. An alternative
subset with the same sum imposes an equation on at least one weight. Once all other weights
are fixed, that equation determines at most one value for the remaining weight.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint author draft
of 8 January 2007, Example 10.4, p. 190, and Ch. 15 introduction, p. 269,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The integer map is the source's;
its exact output encoding and finite collision analysis below make no claim about one-wayness.
-/

public section

namespace ComplexityTheory.PlantedSum

open Finset

/-- **Public integer weights with their planted subset sum.**
Each entry of the array represents a weight from $1$ through $Q$, inclusive, by adding one to
its zero-based index. Return the unchanged array and the ordinary natural sum of the selected
weights. The empty subset produces zero. This is not summation modulo a power of two.

Source: Arora and Barak, 8 January 2007 draft, Example 10.4, p. 190, and Ch. 15, p. 269,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source uses positive $m$-bit weights
with $m=10n$ in Example 10.4, and a different range on p. 269. Here the range is explicit. -/
@[expose] def planted {n Q : ℕ} (a : Fin n → Fin Q) (S : Finset (Fin n)) :=
  (a, ∑ i ∈ S, ((a i).val + 1))

/-- **An exact fixed-width encoding of the planted sum.**
For $n$ weights in $1,\ldots,Q$, the sum fits in $\lceil\log_2(nQ+1)\rceil$ bits. Encoding and
then decoding at that width returns the same natural number for every mask. When $n,Q>0$ the
all-maximum array and full mask attain $nQ$; no smaller unsigned fixed width works for all arrays.

Source: Arora and Barak, 8 January 2007 draft, Example 10.4, p. 190,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The displayed map uses an integer sum.
The width below accounts for carries; the stated $m$-bit output field need not hold that sum. -/
theorem exact_width {n Q : ℕ} (a : Fin n → Fin Q) (S : Finset (Fin n)) :
    (BitVec.ofNat (Nat.clog 2 (n * Q + 1)) (planted a S).2).toNat = (planted a S).2 ∧
    (0 < Q → ∀ w, (∀ (b : Fin n → Fin Q) (T : Finset (Fin n)), (planted b T).2 < 2 ^ w) →
      Nat.clog 2 (n * Q + 1) ≤ w) := by
  have hb : (planted a S).2 ≤ n * Q := calc
    _ ≤ ∑ _i ∈ S, Q := sum_le_sum fun i _ ↦ (a i).isLt
    _ ≤ _ := by
      simp only [sum_const, smul_eq_mul]; gcongr; exact S.card_le_univ.trans_eq (by simp)
  constructor
  · rw [BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt ((Nat.lt_succ_of_le hb).trans_le (Nat.le_pow_clog (by decide) _))
  intro hQ w h
  let top : Fin Q := ⟨Q - 1, by omega⟩
  have maxsum : (planted (fun _ : Fin n ↦ top) univ).2 = n * Q := by
    simp [planted, top, Nat.sub_add_cancel hQ]
  exact Nat.clog_le_of_le_pow (maxsum ▸ h (fun _ ↦ top) univ)

private theorem pivot {n Q : ℕ} (S T : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) (ho : i ∉ T)
    {a b : Fin n → Fin Q} (ha : (planted a S).2 = (planted a T).2)
    (hb : (planted b S).2 = (planted b T).2) (same : ∀ j ≠ i, a j = b j) : a = b := by
  have hT : (planted a T).2 = (planted b T).2 := by
    apply sum_congr rfl; intro j hj; rw [same j (fun he ↦ ho (he ▸ hj))]
  have hS : (∑ j ∈ S.erase i, ((a j).val + 1)) = ∑ j ∈ S.erase i, ((b j).val + 1) := by
    apply sum_congr rfl; intro j hj; rw [same j (mem_erase.mp hj).1]
  have h := ha.trans (hT.trans hb.symm)
  change (∑ j ∈ S, ((a j).val + 1)) = ∑ j ∈ S, ((b j).val + 1) at h
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ (fun j ↦ (b j).val + 1) hi, hS] at h
  funext j; by_cases he : j = i
  · subst j; apply Fin.ext; omega
  · exact same j he

private theorem pair_count {n Q : ℕ} (S T : Finset (Fin n)) (hne : S ≠ T) :
    (univ.filter (fun a : Fin n → Fin Q ↦ (planted a S).2 = (planted a T).2)).card ≤
      Q ^ (n - 1) := by
  classical
  have h : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∈ T ∧ i ∉ S) := by
    by_contra! h; apply hne; ext i; specialize h i; tauto
  obtain ⟨i, hi⟩ := h
  let C := univ.filter (fun a : Fin n → Fin Q ↦ (planted a S).2 = (planted a T).2)
  let forget (a : C) (j : {j : Fin n // j ≠ i}) := a.val j
  have inj : Function.Injective forget := by
    intro a b he; apply Subtype.ext
    have same (j) (hj : j ≠ i) : a.val j = b.val j := congrFun he ⟨j, hj⟩
    have ha := (mem_filter.mp a.prop).2; have hb := (mem_filter.mp b.prop).2
    rcases hi with h | h
    · exact pivot S T i h.1 h.2 ha hb same
    · exact pivot T S i h.1 h.2 ha.symm hb.symm same
  have hc := Fintype.card_le_of_injective forget inj
  rw [Fintype.card_coe] at hc
  simpa only [Fintype.card_fun, Fintype.card_fin, Fintype.card_subtype_compl,
    Fintype.card_subtype_eq] using hc

/-- **A second mask matching the planted integer sum is rare.**
Fix any subset of the $n$ positions. Among uniformly independently chosen integer weights from
$1$ through $Q$, the probability that any different subset has the same sum is at most
$(2^n - 1)/Q$ for $Q>0$ and $n>0$. The division-free count below also covers empty ranges and
zero positions. The public weights agree in any preimage because they are part of the output.

Source: Arora and Barak, 8 January 2007 draft, Example 10.4, p. 190, and Ch. 15, p. 269,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The planted distribution is from the
source. The information-theoretic ambiguity bound is supplied here; it is not an inversion bound. -/
theorem ambiguous_count {n Q : ℕ} (S : Finset (Fin n)) :
    (univ.filter (fun a : Fin n → Fin Q ↦ ∃ T : Finset (Fin n), T ≠ S ∧
      planted a T = planted a S)).card ≤ (2 ^ n - 1) * Q ^ (n - 1) := by
  classical
  let other := (univ : Finset (Finset (Fin n))).erase S
  let same (T : Finset (Fin n)) := univ.filter (fun a : Fin n → Fin Q ↦
    (planted a T).2 = (planted a S).2)
  have hcov : univ.filter (fun a : Fin n → Fin Q ↦ ∃ T : Finset (Fin n), T ≠ S ∧
      planted a T = planted a S) ⊆ other.biUnion same := by
    intro a ha; obtain ⟨T, hn, he⟩ := (mem_filter.mp ha).2
    exact mem_biUnion.mpr ⟨T, mem_erase.mpr ⟨hn, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd he⟩⟩
  calc
    _ ≤ _ := card_le_card hcov
    _ ≤ ∑ T ∈ other, (same T).card := card_biUnion_le
    _ ≤ ∑ _T ∈ other, Q ^ (n - 1) := sum_le_sum fun T h ↦ pair_count T S (mem_erase.mp h).1
    _ = _ := by simp [other, Fintype.card_finset]

/-- **The planted target law weights each target by its number of witnesses.**
Draw an ordered array of $n$ positive weights uniformly from $1,\ldots,Q$, and independently
draw a uniform mask. For fixed public array $b$ and target $y$, the number of seed pairs giving
$(b,y)$ is exactly the number of subsets with sum $y$ under $b$. The total number of seed pairs
is $Q^n 2^n$. In particular this is not the experiment of choosing a target independently.

Source: Arora and Barak, 8 January 2007 draft, Example 10.4, p. 190, and Ch. 15, p. 269,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This gives the exact finite law of the
source's experiment of sampling weights and planting a uniformly chosen subset. -/
theorem planted_fibers {n Q : ℕ} (b : Fin n → Fin Q) (y : ℕ) :
    (univ.filter (fun z : (Fin n → Fin Q) × Finset (Fin n) ↦ planted z.1 z.2 = (b, y))).card =
      (univ.filter (fun S ↦ (planted b S).2 = y)).card ∧
    Fintype.card ((Fin n → Fin Q) × Finset (Fin n)) = Q ^ n * 2 ^ n := by
  constructor
  · let good := univ.filter (fun S ↦ (planted b S).2 = y)
    have he : univ.filter (fun z : (Fin n → Fin Q) × Finset (Fin n) ↦ planted z.1 z.2 = (b, y)) =
        good.image (Prod.mk b) := by
      apply Finset.ext; rintro ⟨a, S⟩
      constructor
      · intro hz; have he := (mem_filter.mp hz).2
        have hab : a = b := congrArg Prod.fst he
        subst a
        exact mem_image.mpr ⟨S, mem_filter.mpr ⟨mem_univ _, congrArg Prod.snd he⟩, rfl⟩
      · intro hz; obtain ⟨T, hT, he⟩ := mem_image.mp hz
        obtain rfl := congrArg Prod.fst he
        obtain rfl := congrArg Prod.snd he
        exact mem_filter.mpr ⟨mem_univ _, Prod.ext rfl (mem_filter.mp hT).2⟩
    rw [he, card_image_of_injective _ (fun _ _ h ↦ congrArg Prod.snd h)]
  · simp [Fintype.card_finset]

end ComplexityTheory.PlantedSum
