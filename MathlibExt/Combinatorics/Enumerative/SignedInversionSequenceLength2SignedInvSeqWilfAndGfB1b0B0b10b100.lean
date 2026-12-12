/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import MathlibExt.Combinatorics.Enumerative.SignedInversionSequenceLength2
import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# Signed inversion sequences in class C60

Both forbidden sets have the same avoiders: barred entries are zero, and unbarred
magnitudes are distinct. Counting avoiders of length `n` with `k` bars gives
`r(n+1,k+1) = r(n,k) + (k+2) r(n,k+1)` and `r(n+1,0) = r(n,0)`; the coefficients of
`x^k ∏_{i=1}^{k+1}(1-ix)⁻¹` satisfy the same recurrence and initial values.

Statements from Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of
Length-2 Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C60).
-/

namespace MetaMathlibExt

open Nat PowerSeries

@[expose] public section

private abbrev patterns (b : Bool) : Finset SignedPattern2 :=
  {⟨.gt, true, b⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩, ⟨.eq, false, false⟩}
private abbrev Entry := ℕ × Bool
private structure Valid {n : ℕ} (e : Fin n → Entry) : Prop where
  bound : ∀ i, (e i).1 ≤ i
  bar : ∀ i, (e i).2 = true → (e i).1 = 0
  distinct : ∀ i j, (e i).2 = false → (e j).2 = false → (e i).1 = (e j).1 → i = j
private theorem valid_iff {n : ℕ} (e : Fin n → Entry) (b : Bool) :
    Valid e ↔ (∀ i, (e i).1 ≤ i) ∧ ∀ p ∈ patterns b, ¬ SignedInvSeqContains e p := by
  constructor
  · intro h
    refine ⟨h.bound, ?_⟩
    rintro p hp ⟨i, j, hij, ho, hi, hj⟩
    simp only [patterns, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl | rfl
    · have hz := h.bar i hi
      rw [compare_gt_iff_gt] at ho
      omega
    · have hz := h.bar j hj
      rw [compare_lt_iff_lt] at ho
      omega
    · have hz := h.bar j hj
      rw [compare_lt_iff_lt] at ho
      omega
    · have he := h.distinct i j hi hj (compare_eq_iff_eq.mp ho)
      exact (_root_.ne_of_lt hij) he
  · rintro ⟨bound, avoids⟩
    refine ⟨bound, ?_, ?_⟩
    · intro i hi
      cases n with
      | zero => exact i.elim0
      | succ n =>
        have h0 : (e 0).1 = 0 := Nat.le_zero.mp (bound 0)
        by_cases he : i = 0
        · simpa [he] using h0
        · have hlt : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr he
          by_contra hne
          have ho : compare (e 0).1 (e i).1 = .lt := by
            rw [compare_lt_iff_lt, h0]
            exact Nat.pos_of_ne_zero hne
          cases hb : (e 0).2
          · exact avoids ⟨.lt, false, true⟩ (by simp [patterns]) ⟨0, i, hlt, ho, hb, hi⟩
          · exact avoids ⟨.lt, true, true⟩ (by simp [patterns]) ⟨0, i, hlt, ho, hb, hi⟩
    · intro i j hi hj he
      by_contra hne
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact avoids ⟨.eq, false, false⟩ (by simp [patterns])
          ⟨i, j, hij, compare_eq_iff_eq.mpr he, hi, hj⟩
      · exact avoids ⟨.eq, false, false⟩ (by simp [patterns])
          ⟨j, i, hji, compare_eq_iff_eq.mpr he.symm, hj, hi⟩
private def barCount {n : ℕ} (e : Fin n → Entry) : ℕ :=
  (Finset.univ.filter fun i => (e i).2 = true).card
private theorem barCount_le {n : ℕ} (e : Fin n → Entry) : barCount e ≤ n := by
  simpa [barCount] using Finset.card_filter_le (s := Finset.univ) (p := fun i => (e i).2 = true)
private def dropLast {n : ℕ} (w : {e : Fin (n + 1) → Entry // Valid e}) :
    {e : Fin n → Entry // Valid e} :=
  ⟨Fin.init w.val, fun i => w.property.bound i.castSucc,
    fun i => w.property.bar i.castSucc,
    fun _ _ hi hj he => (Fin.castSucc_injective _) (w.property.distinct _ _ hi hj he)⟩
private def unused {n : ℕ} (w : {e : Fin n → Entry // Valid e}) : Finset (Fin (n + 1)) :=
  Finset.univ.filter fun a => ∀ i, (w.val i).2 = false → (w.val i).1 ≠ a.val
private abbrev Choice {n : ℕ} (w : {e : Fin n → Entry // Valid e}) :=
  {a : Fin (n + 1) // a ∈ unused w}
private def append {n : ℕ} (w : {e : Fin n → Entry // Valid e}) (a : Option (Choice w)) :
    {e : Fin (n + 1) → Entry // Valid e} := by
  let x : Entry := a.elim (0, true) fun a => (a.val.val, false)
  refine ⟨Fin.snoc w.val x, ?_, ?_, ?_⟩
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases a with
      | none => simp [x]
      | some a => simpa [x] using Nat.le_of_lt_succ a.val.isLt
    · simpa using w.property.bound j
  · intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · cases a <;> simp [x]
    · simpa using w.property.bar j
  · intro i j hi hj he
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => rfl
      | cast j =>
        cases a with
        | none => simp [x] at hi
        | some a =>
          have ha := (Finset.mem_filter.mp a.property).2 j
          exact (ha (by simpa using hj) (by simpa [x] using he.symm)).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        cases a with
        | none => simp [x] at hj
        | some a =>
          have ha := (Finset.mem_filter.mp a.property).2 i
          exact (ha (by simpa using hi) (by simpa [x] using he)).elim
      | cast j =>
        exact congrArg Fin.castSucc (w.property.distinct i j (by simpa using hi)
          (by simpa using hj) (by simpa using he))
private theorem drop_append {n : ℕ} (w : {e : Fin n → Entry // Valid e}) (a : Option (Choice w)) :
    dropLast (append w a) = w := by
  apply Subtype.ext
  funext i
  simp [dropLast, append]
private theorem barCount_snoc {n : ℕ} (e : Fin n → Entry) (x : Entry) :
    barCount (Fin.snoc e x) = barCount e + if x.2 = true then 1 else 0 := by
  simp only [barCount, Finset.card_filter, Fin.sum_univ_castSucc, Fin.snoc_castSucc,
    Fin.snoc_last]
private theorem barCount_append {n : ℕ} (w : {e : Fin n → Entry // Valid e})
    (a : Option (Choice w)) :
    barCount (append w a).val = barCount w.val + if a.isNone then 1 else 0 := by
  cases a <;> simp [append, barCount_snoc]
private theorem barCount_drop {n : ℕ} (w : {e : Fin (n + 1) → Entry // Valid e}) :
    barCount w.val =
      barCount (dropLast w).val + if (w.val (Fin.last n)).2 = true then 1 else 0 := by
  change barCount w.val = barCount (Fin.init w.val) + _
  conv_lhs => rw [← Fin.snoc_init_self w.val]
  exact barCount_snoc _ _
private theorem choice_card {n : ℕ} (w : {e : Fin n → Entry // Valid e}) :
    Nat.card (Choice w) = barCount w.val + 1 := by
  let f (i : Fin n) : Fin (n + 1) :=
    ⟨(w.val i).1, Nat.lt_succ_of_le ((w.property.bound i).trans (Nat.le_of_lt i.isLt))⟩
  let plain := Finset.univ.filter fun i => (w.val i).2 = false
  let used := plain.image f
  have hinj : Set.InjOn f plain := by
    intro i hi j hj he
    exact w.property.distinct i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
      (congrArg Fin.val he)
  have hu : unused w = Finset.univ \ used := by
    ext a
    simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      used, Finset.mem_image, plain, not_exists, not_and]
    constructor
    · intro h i hi he
      exact h i hi (congrArg Fin.val he)
    · intro h i hi he
      exact h i (by simp [hi]) (Fin.ext he)
  have hc : (unused w).card + plain.card = n + 1 := by
    rw [hu, ← Finset.card_image_of_injOn hinj]
    simpa [used] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ used)
  have hp : barCount w.val + plain.card = n := by
    have h := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (p := fun i : Fin n => (w.val i).2 = true)
    simpa [barCount, plain, Bool.not_eq_true] using h
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  omega
private abbrev Refined (n k : ℕ) := {w : {e : Fin n → Entry // Valid e} // barCount w.val = k}
private noncomputable def refinedCount (n k : ℕ) : ℕ := Nat.card (Refined n k)
private def lastChoice {n : ℕ} (w : {e : Fin (n + 1) → Entry // Valid e})
    (h : (w.val (Fin.last n)).2 = false) :
    Choice (dropLast w) := by
  refine ⟨⟨(w.val (Fin.last n)).1, Nat.lt_succ_of_le (w.property.bound _)⟩, ?_⟩
  simp only [unused, Finset.mem_filter, Finset.mem_univ, true_and]
  intro i hi he
  have hin := w.property.distinct i.castSucc (Fin.last n) hi h he
  exact (Fin.castSucc_lt_last i).ne hin
private theorem append_lastChoice {n : ℕ} (w : {e : Fin (n + 1) → Entry // Valid e})
    (h : (w.val (Fin.last n)).2 = false) :
    append (dropLast w) (some (lastChoice w h)) = w := by
  apply Subtype.ext
  change Fin.snoc (Fin.init w.val) ((w.val (Fin.last n)).1, false) = w.val
  rw [← h, Prod.eta]
  exact Fin.snoc_init_self _
private theorem append_bar {n : ℕ} (w : {e : Fin (n + 1) → Entry // Valid e})
    (h : (w.val (Fin.last n)).2 = true) : append (dropLast w) none = w := by
  apply Subtype.ext
  change Fin.snoc (Fin.init w.val) (0, true) = w.val
  rw [← w.property.bar _ h, ← h, Prod.eta]
  exact Fin.snoc_init_self _
private abbrev BarLast (n k : ℕ) := {w : Refined (n + 1) k // (w.val.val (Fin.last n)).2 = true}
private abbrev PlainLast (n k : ℕ) := {w : Refined (n + 1) k // (w.val.val (Fin.last n)).2 ≠ true}
private def barEquiv (n k : ℕ) : BarLast n (k + 1) ≃ Refined n k where
  toFun w := ⟨dropLast w.val.val, by
    have h := barCount_drop w.val.val
    simp only [w.property, ite_true] at h
    have hc := w.val.property
    omega⟩
  invFun w := ⟨⟨append w.val none, by simpa [barCount_append] using w.property⟩,
    by simp [append]⟩
  left_inv w := Subtype.ext (Subtype.ext (append_bar w.val.val w.property))
  right_inv w := Subtype.ext (drop_append w.val none)
private def plainEquiv (n k : ℕ) : PlainLast n k ≃ Σ w : Refined n k, Choice w.val where
  toFun w := ⟨⟨dropLast w.val.val, by
    have h := barCount_drop w.val.val
    simpa [w.property] using h.symm.trans w.val.property⟩,
    lastChoice w.val.val (Bool.eq_false_of_not_eq_true w.property)⟩
  invFun wa := ⟨⟨append wa.1.val (some wa.2), by
    simpa [barCount_append] using wa.1.property⟩, by simp [append]⟩
  left_inv w := Subtype.ext (Subtype.ext
    (append_lastChoice w.val.val (Bool.eq_false_of_not_eq_true w.property)))
  right_inv wa := by
    rcases wa with ⟨w, a⟩
    apply Sigma.ext (Subtype.ext (drop_append w.val (some a)))
    apply (Subtype.heq_iff_coe_eq (fun x => by
      change x ∈ unused (dropLast (append w.val (some a))) ↔ x ∈ unused w.val
      rw [drop_append])).mpr
    apply Fin.ext
    simp [lastChoice, append]
private theorem refined_succ_succ (n k : ℕ) :
    refinedCount (n + 1) (k + 1) =
      refinedCount n k + (k + 2) * refinedCount n (k + 1) := by
  classical
  let _ (m : ℕ) : Finite {e : Fin m → Entry // Valid e} := by
    change Set.Finite {e : Fin m → Entry | Valid e}
    apply (Set.Finite.pi fun i : Fin m => (Set.finite_Iic i.val).prod
      (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
    intro e h i _
    exact ⟨h.bound i, Set.mem_univ _⟩
  let _ := Fintype.ofFinite (Refined n (k + 1))
  rw [refinedCount, ← Nat.card_congr
    (Equiv.sumCompl fun w : Refined (n + 1) (k + 1) => (w.val.val (Fin.last n)).2 = true),
    Nat.card_sum, Nat.card_congr (barEquiv n k), Nat.card_congr (plainEquiv n (k + 1)),
    Nat.card_sigma]
  simp only [choice_card]
  simp_rw [show ∀ w : Refined n (k + 1), barCount w.val.val = k + 1 from fun w => w.property]
  simp [refinedCount, Nat.card_eq_fintype_card, mul_comm]
private theorem refined_succ_zero (n : ℕ) : refinedCount (n + 1) 0 = refinedCount n 0 := by
  classical
  let _ (m : ℕ) : Finite {e : Fin m → Entry // Valid e} := by
    change Set.Finite {e : Fin m → Entry | Valid e}
    apply (Set.Finite.pi fun i : Fin m => (Set.finite_Iic i.val).prod
      (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
    intro e h i _
    exact ⟨h.bound i, Set.mem_univ _⟩
  let _ := Fintype.ofFinite (Refined n 0)
  have he : IsEmpty (BarLast n 0) := ⟨fun w => by
    have h := barCount_drop w.val.val
    simp only [w.property, ite_true] at h
    have hc := w.val.property
    omega⟩
  let _ := he
  rw [refinedCount, ← Nat.card_congr
    (Equiv.sumCompl fun w : Refined (n + 1) 0 => (w.val.val (Fin.last n)).2 = true),
    Nat.card_sum, Nat.card_of_isEmpty, zero_add, Nat.card_congr (plainEquiv n 0),
    Nat.card_sigma]
  simp_rw [choice_card, show ∀ w : Refined n 0, barCount w.val.val = 0 from fun w => w.property]
  simp [refinedCount, Nat.card_eq_fintype_card]
private theorem refined_zero_zero : refinedCount 0 0 = 1 := by
  rw [refinedCount, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun u v => Subtype.ext (Subtype.ext (funext fun i => i.elim0))⟩, ?_⟩
  refine ⟨⟨⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun i => i.elim0⟩, ?_⟩⟩
  simp [barCount]
private theorem refined_zero_succ (k : ℕ) : refinedCount 0 (k + 1) = 0 := by
  have he : IsEmpty (Refined 0 (k + 1)) := ⟨fun w => by
    have hc := w.property
    simp [barCount] at hc⟩
  let _ := he
  exact Nat.card_of_isEmpty
private theorem count_sum (n : ℕ) :
    Nat.card {e : Fin n → Entry // Valid e} = ∑ k ∈ Finset.range (n + 1), refinedCount n k := by
  classical
  let _ (m : ℕ) : Finite {e : Fin m → Entry // Valid e} := by
    change Set.Finite {e : Fin m → Entry | Valid e}
    apply (Set.Finite.pi fun i : Fin m => (Set.finite_Iic i.val).prod
      (Set.finite_univ : (Set.univ : Set Bool).Finite)).subset
    intro e h i _
    exact ⟨h.bound i, Set.mem_univ _⟩
  let f (w : {e : Fin n → Entry // Valid e}) : Fin (n + 1) :=
    ⟨barCount w.val, Nat.lt_succ_of_le (barCount_le w.val)⟩
  have hf (k : Fin (n + 1)) :
      Nat.card {w : {e : Fin n → Entry // Valid e} // f w = k} = refinedCount n k :=
    Nat.card_congr (Equiv.subtypeEquivRight fun w => Fin.ext_iff)
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv f), Nat.card_sigma]
  simp_rw [hf]
  exact Fin.sum_univ_eq_sum_range _ _
private noncomputable def term (j : ℕ) : ℚ⟦X⟧ :=
  X ^ j * ∏ i ∈ Finset.Icc 1 (j + 1), (1 - (i : ℚ⟦X⟧) * X)⁻¹
private theorem term_succ (j : ℕ) :
    term (j + 1) = X * term j * (1 - ((j + 2 : ℕ) : ℚ⟦X⟧) * X)⁻¹ := by
  simp only [term, pow_succ, Finset.prod_Icc_succ_top (by omega : 1 ≤ j + 1 + 1)]
  ring
private theorem term_relation (j : ℕ) :
    term (j + 1) * (1 - ((j + 2 : ℕ) : ℚ⟦X⟧) * X) = X * term j := by
  rw [term_succ, mul_assoc, mul_comm (1 - ((j + 2 : ℕ) : ℚ⟦X⟧) * X)⁻¹,
    PowerSeries.mul_inv_cancel _ (by simp), mul_one]
private theorem term_coeff_succ (n j : ℕ) :
    coeff (n + 1) (term (j + 1)) =
      coeff n (term j) + (j + 2 : ℕ) * coeff n (term (j + 1)) := by
  have h : term (j + 1) - ((j + 2 : ℕ) : ℚ⟦X⟧) * (X * term (j + 1)) = X * term j := by
    rw [← term_relation j]
    ring
  have hc := congrArg (coeff (n + 1)) h
  simp only [map_sub, coeff_natCast_mul, coeff_succ_X_mul] at hc
  linarith
private theorem term_zero_coeff_zero : coeff 0 (term 0) = 1 := by
  simp [term, coeff_zero_eq_constantCoeff_apply]
private theorem term_succ_coeff_zero (j : ℕ) : coeff 0 (term (j + 1)) = 0 := by
  rw [term_succ]
  simp [coeff_zero_eq_constantCoeff_apply]
private theorem term_zero_coeff_succ (n : ℕ) : coeff (n + 1) (term 0) = coeff n (term 0) := by
  have hm : term 0 * (1 - X) = 1 := by
    simp only [term, zero_add, pow_zero, one_mul, Finset.Icc_self, Finset.prod_singleton,
      Nat.cast_one, one_mul]
    rw [mul_comm, PowerSeries.mul_inv_cancel _ (by simp)]
  have h : term 0 - X * term 0 = 1 := by
    rw [← hm]
    ring
  have hc := congrArg (coeff (n + 1)) h
  simp only [map_sub, coeff_succ_X_mul, coeff_one, Nat.succ_ne_zero, ite_false] at hc
  exact sub_eq_zero.mp hc
private theorem refined_eq_coeff (n j : ℕ) :
    (refinedCount n j : ℚ) = coeff n (term j) := by
  induction n generalizing j with
  | zero =>
    cases j with
    | zero => rw [refined_zero_zero, Nat.cast_one, term_zero_coeff_zero]
    | succ j => rw [refined_zero_succ, Nat.cast_zero, term_succ_coeff_zero]
  | succ n ih =>
    cases j with
    | zero => rw [refined_succ_zero, term_zero_coeff_succ, ih]
    | succ j =>
      rw [refined_succ_succ, Nat.cast_add, Nat.cast_mul, ih, ih, term_coeff_succ]

/-- **Signed inversion sequences avoiding $\{\bar1\bar0, \bar0\bar1, 0\bar1, 00\}$.** For a set $B$
of length-2 signed patterns (a bar marks a barred letter), let $|\bar I_n(B)|$ be the number of
signed inversion sequences of length $n$ avoiding every pattern of $B$, and let
$F_B(x) = \sum_{n \ge 0} |\bar I_n(B)| x^n \in \mathbb{Q}[[x]]$. Let
$B = \{\bar1\bar0, \bar0\bar1, 0\bar1, 00\}$ and $C = \{\bar10, \bar0\bar1, 0\bar1, 00\}$. Then
$|\bar I_n(B)| = |\bar I_n(C)|$ for every $n \ge 0$, and for every $n \ge 0$ the coefficient of
$x^n$ in $F_B(x)$ equals the coefficient of $x^n$ in
$\sum_{j=0}^{n} x^j \prod_{i=1}^{j+1} (1 - ix)^{-1}$.

The terms with $j > n$ are divisible by $x^{n+1}$, so this says
$F_B(x) = \sum_{j \ge 0} x^j / \prod_{i=1}^{j+1} (1 - ix)$.

Source: Toufik Mansour and Amir Safadi, *Signed Inversion Sequences Avoiding a Set of Length-2
Signed Patterns*, INTEGERS 26 (2026), Article A74, Theorem 3 (C60) (`integers-2026-A74-thm-3`). -/
public theorem signedInvSeq_wilf_and_gf_b1b0_b0b1_0b1_00 :
    signedInvAvoidCount {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩} =
      signedInvAvoidCount {⟨.gt, true, false⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
          ⟨.eq, false, false⟩} ∧
    ∀ n, coeff n (signedInvAvoidGF {⟨.gt, true, true⟩, ⟨.lt, true, true⟩, ⟨.lt, false, true⟩,
        ⟨.eq, false, false⟩}) =
      coeff n (∑ j ∈ Finset.range (n + 1), X ^ j * ∏ i ∈ Finset.Icc 1 (j + 1), (1 - (i : ℚ⟦X⟧) *
            X)⁻¹)
    := by
  constructor
  · funext n
    rw [signedInvAvoidCount_eq_card, signedInvAvoidCount_eq_card]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun e =>
      (valid_iff e true).symm.trans (valid_iff e false))
  · intro n
    rw [coeff_signedInvAvoidGF]
    change (signedInvAvoidCount (patterns true) n : ℚ) =
      coeff n (∑ j ∈ Finset.range (n + 1), term j)
    rw [signedInvAvoidCount_eq_card,
      Nat.card_congr (Equiv.subtypeEquivRight fun e => (valid_iff e true).symm),
      count_sum, Nat.cast_sum, map_sum]
    exact Finset.sum_congr rfl fun j _ => refined_eq_coeff n j

end

end MetaMathlibExt
