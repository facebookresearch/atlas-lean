/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.MeteredParkingFunctions
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Powerset
import MathlibExt.Combinatorics.Enumerative.PollakPartialParkingFunctions

/-!
# Counting parking-function shuffles

For $1 \le m \le n$ and $1 \le k \le n$, the $(m,n)$-parking-function shuffles with
parameter $k$ are counted by choosing the positions of their high letters and then choosing
one parking word on each side of the gap. Either word may be empty.

## References

* Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking Functions*,
  INTEGERS 25 (2025), Article A73, pp. 1–37, Definition 5 (p. 20) and Lemma 4 (p. 22),
  https://math.colgate.edu/~integers/z73/z73.pdf.
* Persi Diaconis and Angela Hicks, *Probabilizing parking functions*, Advances in Applied
  Mathematics 89 (2017), pp. 125–155, p. 129 (the square parking shuffle).
* Richard Kenyon and Mei Yin, *Parking Functions: From Combinatorics to Probability*, Methodology
  and Computing in Applied Probability 25 (2023), Article 32, pp. 1–30, Section 2 (partial
  parking functions and their count).
-/

namespace MetaMathlibExt

open Finset

private theorem card_filter_restrict {a b : ℕ} (s : Finset (Fin b)) (e : Fin a ≃ ↥s)
    (p : Fin b → Prop) [DecidablePred p] (hp : ∀ i, p i → i ∈ s) :
    (univ.filter fun i => p (e i)).card = (univ.filter p).card := by
  refine card_nbij (fun i => (e i).val) ?_ ?_ ?_
  · intro i hi
    simpa only [mem_coe, mem_filter, mem_univ, true_and] using hi
  · intro i _ j _ h
    exact e.injective (Subtype.ext h)
  · intro i hi
    have hpi : p i := by simpa only [mem_coe, mem_filter, mem_univ, true_and] using hi
    obtain ⟨j, hj⟩ := e.surjective ⟨i, hp i hpi⟩
    have hv : (e j).val = i := congrArg Subtype.val hj
    exact ⟨j, mem_filter.mpr ⟨mem_univ _, hv.symm ▸ hpi⟩, hv⟩

private theorem shuffle_iff_parts {m' n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {s : Finset (Fin m')} (hs : s.card = n - k)
    (el : Fin (m' - (n - k)) ≃ ↥(sᶜ : Finset (Fin m'))) (eh : Fin (n - k) ≃ ↥s)
    (π : Fin m' → Fin n) (a : Fin (m' - (n - k)) → Fin (k - 1))
    (b : Fin (n - k) → Fin (n - k))
    (ha : ∀ i, (π (el i)).val = (a i).val) (hb : ∀ i, (π (eh i)).val = k + (b i).val) :
    IsParkingShuffle m' n k π ↔
      IsPartialParkingFunction (m' - (n - k)) (k - 1) a ∧ IsParkingFunction (n - k) b := by
  have high : ∀ i, i ∈ s ↔ k ≤ (π i).val := by
    intro i
    by_cases hi : i ∈ s
    · obtain ⟨j, hj⟩ := eh.surjective ⟨i, hi⟩
      have h := hb j
      rw [hj] at h
      simp [hi, h]
    · obtain ⟨j, hj⟩ := el.surjective ⟨i, mem_compl.mpr hi⟩
      have h := ha j
      rw [hj] at h
      have := (a j).isLt
      simp [hi, h, show ¬ k ≤ (a j).val by omega]
  have low : ∀ i, i ∈ (sᶜ : Finset (Fin m')) ↔ (π i).val < k - 1 := by
    intro i
    by_cases hi : i ∈ s
    · have := (high i).mp hi
      simp [hi, show ¬ (π i).val < k - 1 by omega]
    · obtain ⟨j, hj⟩ := el.surjective ⟨i, mem_compl.mpr hi⟩
      have h := ha j
      rw [hj] at h
      simp [hi, h, (a j).isLt]
  have gap (i : Fin m') : (π i).val + 1 ≠ k := by
    by_cases hi : i ∈ s
    · have := (high i).mp hi
      omega
    · have := (low i).mp (mem_compl.mpr hi)
      omega
  have highs : univ.filter (fun i => k < (π i).val + 1) = s := by
    ext i
    simp only [mem_filter, mem_univ, true_and, high]
    omega
  have lows : univ.filter (fun i => (π i).val + 1 < k) = sᶜ := by
    ext i
    simp only [mem_filter, mem_univ, true_and, low]
    omega
  have lo_count (j : Fin (k - 1)) :
      (univ.filter fun i => j ≤ a i).card =
        (univ.filter fun i => j.val ≤ (π i).val ∧ (π i).val < k - 1).card := by
    have h := card_filter_restrict _ el (fun i => j.val ≤ (π i).val ∧ (π i).val < k - 1)
      (fun i hi => (low i).mpr hi.2)
    simpa only [ha, (a _).isLt, and_true, Fin.le_def] using h
  have hi_count (j : Fin (n - k)) :
      (univ.filter fun i => j ≤ b i).card =
        (univ.filter fun i => k + j.val ≤ (π i).val).card := by
    have h := card_filter_restrict _ eh (fun i => k + j.val ≤ (π i).val)
      (fun i hi => (high i).mpr (by omega))
    simpa only [hb, Nat.add_le_add_iff_left, Fin.le_def] using h
  have hlo : (sᶜ : Finset (Fin m')).card = m' + 1 + k - n - 1 := by
    rw [card_compl, Fintype.card_fin, hs]
    omega
  unfold IsParkingShuffle IsPartialParkingFunction
  rw [isParkingFunction_iff_card_filter_ge, highs, lows, hs, hlo]
  constructor
  · rintro ⟨_, _, _, hl, hh⟩
    refine ⟨fun j => ?_, fun j => ?_⟩
    · rw [lo_count]
      exact hl _ j.isLt
    · rw [hi_count, Nat.sub_sub]
      exact hh _ (mem_Ico.mpr ⟨by omega, by have := j.isLt; omega⟩)
  · rintro ⟨hl, hh⟩
    refine ⟨gap, rfl, rfl, fun j hj => ?_, fun j hj => ?_⟩
    · exact (lo_count ⟨j, hj⟩).symm ▸ hl ⟨j, hj⟩
    · obtain ⟨hj₁, hj₂⟩ := mem_Ico.mp hj
      let l : Fin (n - k) := ⟨j - k, by omega⟩
      have h := hh l
      rw [hi_count] at h
      have h₁ : k + l.val = j := by dsimp [l]; omega
      have h₂ : n - k - l.val = n - j := by dsimp [l]; omega
      rwa [h₁, h₂] at h

private noncomputable def shuffleEquiv {m' n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) :
    {π : Fin m' → Fin n // IsParkingShuffle m' n k π} ≃
      {s : Finset (Fin m') // s.card = n - k} ×
        ({a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a} ×
          {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}) := by
  classical
  let S := {s : Finset (Fin m') // s.card = n - k}
  let A := {a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a}
  let B := {b : Fin (n - k) → Fin (n - k) // IsParkingFunction _ b}
  let el (s : S) : Fin (m' - (n - k)) ≃ ↥(s.valᶜ : Finset (Fin m')) :=
    have hc : (s.valᶜ : Finset (Fin m')).card = m' - (n - k) := by
      rw [card_compl, Fintype.card_fin, s.property]
    ((s.valᶜ : Finset (Fin m')).orderIsoOfFin hc).toEquiv
  let eh (s : S) : Fin (n - k) ≃ ↥s.val := (s.val.orderIsoOfFin s.property).toEquiv
  let join (s : S) (a : Fin (m' - (n - k)) → Fin (k - 1))
      (b : Fin (n - k) → Fin (n - k)) (i : Fin m') : Fin n :=
    if hi : i ∈ s.val then
      ⟨k + (b ((eh s).symm ⟨i, hi⟩)).val, by
        have := (b ((eh s).symm ⟨i, hi⟩)).isLt
        omega⟩
    else
      ⟨(a ((el s).symm ⟨i, mem_compl.mpr hi⟩)).val, by
        have := (a ((el s).symm ⟨i, mem_compl.mpr hi⟩)).isLt
        omega⟩
  have join_low (s : S) (a : Fin (m' - (n - k)) → Fin (k - 1))
      (b : Fin (n - k) → Fin (n - k)) (i : Fin (m' - (n - k))) :
      (join s a b (el s i)).val = (a i).val := by
    have hi := mem_compl.mp (el s i).property
    simp only [join, dite_eq_right hi]
    change (a ((el s).symm (el s i))).val = _
    rw [Equiv.symm_apply_apply]
  have join_high (s : S) (a : Fin (m' - (n - k)) → Fin (k - 1))
      (b : Fin (n - k) → Fin (n - k)) (i : Fin (n - k)) :
      (join s a b (eh s i)).val = k + (b i).val := by
    simp only [join, dite_eq_left (eh s i).property]
    change k + (b ((eh s).symm (eh s i))).val = _
    rw [Equiv.symm_apply_apply]
  let assemble (v : S × (A × B)) : {π : Fin m' → Fin n // IsParkingShuffle m' n k π} :=
    ⟨join v.1 v.2.1 v.2.2, (shuffle_iff_parts hk hkn v.1.property (el v.1) (eh v.1) _ _ _
      (join_low v.1 _ _) (join_high v.1 _ _)).mpr ⟨v.2.1.property, v.2.2.property⟩⟩
  have high_indices (v : S × (A × B)) : univ.filter (fun i => k ≤ ((assemble v).val i).val) =
      v.1.val := by
    ext i
    change (i ∈ univ.filter fun j => k ≤ (join v.1 v.2.1 v.2.2 j).val) ↔ _
    simp only [mem_filter, mem_univ, true_and, join]
    split <;> rename_i hi
    · simp [hi]
    · have := (v.2.1.val ((el v.1).symm ⟨i, mem_compl.mpr hi⟩)).isLt
      exact iff_of_false (by dsimp; omega) hi
  refine (Equiv.ofBijective assemble ⟨?_, ?_⟩).symm
  · rintro ⟨s, a, b⟩ ⟨s', a', b'⟩ h
    have heq : s = s' := Subtype.ext ((high_indices ⟨s, a, b⟩).symm.trans
      ((congrArg (fun v => univ.filter fun i => k ≤ (v.val i).val) h).trans
        (high_indices ⟨s', a', b'⟩)))
    subst s'
    have hal : a = a' := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact (join_low s a b i).symm.trans ((congrArg (fun v => (v.val (el s i)).val) h).trans
        (join_low s a' b' i))
    have hbh : b = b' := by
      apply Subtype.ext
      funext i
      apply Fin.ext
      exact Nat.add_left_cancel ((join_high s a b i).symm.trans
        ((congrArg (fun v => (v.val (eh s i)).val) h).trans (join_high s a' b' i)))
    rw [hal, hbh]
  · rintro ⟨π, hπ⟩
    have hshape := hπ
    unfold IsParkingShuffle at hshape
    obtain ⟨hgap, _, hcard, _, _⟩ := hshape
    let s : S := ⟨univ.filter fun i => k ≤ (π i).val, by
      convert hcard using 2
      ext i
      simp only [mem_filter, mem_univ, true_and]
      omega⟩
    have mem_high (i : Fin (n - k)) : k ≤ (π (eh s i)).val :=
      (mem_filter.mp (eh s i).property).2
    have mem_low (i : Fin (m' - (n - k))) : (π (el s i)).val < k - 1 := by
      have hl := mem_compl.mp (el s i).property
      change ¬ (el s i).val ∈ univ.filter (fun i => k ≤ (π i).val) at hl
      simp only [mem_filter, mem_univ, true_and] at hl
      have := hgap (el s i)
      omega
    let a (i : Fin (m' - (n - k))) : Fin (k - 1) := ⟨(π (el s i)).val, mem_low i⟩
    let b (i : Fin (n - k)) : Fin (n - k) := ⟨(π (eh s i)).val - k, by
      have hlt := (π (eh s i)).isLt
      change (π (eh s i)).val < n at hlt
      have := mem_high i
      omega⟩
    have hb (i : Fin (n - k)) : (π (eh s i)).val = k + (b i).val := by
      dsimp [b]
      have := mem_high i
      omega
    have hparts := (shuffle_iff_parts hk hkn s.property (el s) (eh s) π a b (fun _ => rfl) hb).mp hπ
    refine ⟨⟨s, ⟨a, hparts.1⟩, ⟨b, hparts.2⟩⟩, Subtype.ext ?_⟩
    funext i
    by_cases hi : i ∈ s.val
    · obtain ⟨j, hj⟩ := (eh s).surjective ⟨i, hi⟩
      have hji := congrArg Subtype.val hj
      change ((eh s j).val : Fin m') = i at hji
      rw [← hji]
      apply Fin.ext
      exact (join_high s a b j).trans (hb j).symm
    · obtain ⟨j, hj⟩ := (el s).surjective ⟨i, mem_compl.mpr hi⟩
      have hji := congrArg Subtype.val hj
      change ((el s j).val : Fin m') = i at hji
      rw [← hji]
      exact Fin.ext (join_low s a b j)

private theorem card_partial (s t : ℕ) (hst : s ≤ t) :
    Fintype.card {f : Fin s → Fin t // IsPartialParkingFunction s t f} =
      if s = 0 then 1 else (t + 1 - s) * (t + 1) ^ (s - 1) := by
  by_cases hs : s = 0
  · subst s
    have h : IsPartialParkingFunction 0 t Fin.elim0 := by intro j; simp
    let : Unique {f : Fin 0 → Fin t // IsPartialParkingFunction 0 t f} :=
      ⟨⟨⟨Fin.elim0, h⟩⟩, fun f => Subtype.ext (funext fun i => i.elim0)⟩
    exact (Fintype.card_unique
      (α := {f : Fin 0 → Fin t // IsPartialParkingFunction 0 t f})).trans
        (ite_eq_left (show (0 : ℕ) = 0 from rfl)).symm
  · rw [ite_eq_right hs, ← Nat.card_eq_fintype_card]
    exact PollakPartialParking.pollak_partial_parking_functions_card s t (Nat.pos_of_ne_zero hs) hst

private theorem card_full (r : ℕ) :
    Fintype.card {f : Fin r → Fin r // IsParkingFunction r f} = (r + 1) ^ (r - 1) := by
  change Fintype.card {f : Fin r → Fin r // IsPartialParkingFunction r r f} = _
  rw [card_partial r r le_rfl, Nat.add_sub_cancel_left, one_mul]
  split <;> rename_i hr
  · simp [hr]
  · rfl

/-- **Number of parking-function shuffles.** Let $1 \le m \le n$ and $1 \le k \le n$, and write
$\mathrm{Sh}_m(k - 1, n - k)$ for the set of $(m, n)$-parking-function shuffles with parameter
$k$, words of length $m - 1$ with entries in $\{0, \dots, n-1\}$. Then
$|\mathrm{Sh}_m(k - 1, n - k)|$ equals $\binom{m-1}{n-k}(n-m+1)\,k^{m-n+k-2}(n-k+1)^{n-k-1}$
if $k > n - m + 1$, equals $m^{m-2}$ if $k = n - m + 1$, and equals $0$ if $k < n - m + 1$.
The exponent $-1$ occurs only on the base $1$ (at $k = n$, and at $m = 1$), and $1^{-1} = 1$.

Source: Spencer Daugherty, Pamela E. Harris, Ian Klein, and Matt McClinton, *Metered Parking
Functions*, INTEGERS 25 (2025), Article A73, Lemma 4 (`integers-2025-A73-lem-4`). -/
public theorem isParkingShuffle_card {m' n k : ℕ} (hmn : m' + 1 ≤ n)
    (hk : k ∈ Finset.Icc 1 n) :
    (Finset.univ.filter fun π : Fin m' → Fin n => IsParkingShuffle m' n k π).card =
      if n - (m' + 1) + 1 < k then
        m'.choose (n - k) * (n - (m' + 1) + 1) * k ^ (m' + 1 + k - n - 2) *
          (n - k + 1) ^ (n - k - 1)
      else if k = n - (m' + 1) + 1 then (m' + 1) ^ (m' + 1 - 2)
      else 0 := by
  classical
  obtain ⟨hkpos, hkn⟩ := mem_Icc.mp hk
  have hpos : 0 < k := hkpos
  have hbase : n - (m' + 1) + 1 = n - m' := by omega
  have hcount : (univ.filter fun π : Fin m' → Fin n => IsParkingShuffle m' n k π).card =
      m'.choose (n - k) *
        (Fintype.card {a : Fin (m' - (n - k)) → Fin (k - 1) // IsPartialParkingFunction _ _ a} *
          (n - k + 1) ^ (n - k - 1)) := by
    rw [← Fintype.card_subtype, Fintype.card_congr (shuffleEquiv hpos hkn), Fintype.card_prod,
      Fintype.card_prod, Fintype.card_finset_len, Fintype.card_fin, card_full]
  rw [hcount, card_partial _ _ (by omega)]
  rcases lt_trichotomy (n - (m' + 1) + 1) k with hlt | heq | hgt
  · rw [ite_eq_left hlt, ite_eq_right (show m' - (n - k) ≠ 0 by omega)]
    have h₁ : k - 1 + 1 - (m' - (n - k)) = n - (m' + 1) + 1 := by omega
    have h₂ : m' - (n - k) - 1 = m' + 1 + k - n - 2 := by omega
    rw [h₁, show k - 1 + 1 = k by omega, h₂]
    simp only [mul_assoc]
  · rw [ite_eq_right (show ¬ n - (m' + 1) + 1 < k by omega), ite_eq_left heq.symm,
      ite_eq_left (show m' - (n - k) = 0 by omega), one_mul,
      show n - k = m' by omega, Nat.choose_self, one_mul, show m' + 1 - 2 = m' - 1 by omega]
  · rw [ite_eq_right (show ¬ n - (m' + 1) + 1 < k by omega),
      ite_eq_right (show k ≠ n - (m' + 1) + 1 by omega),
      Nat.choose_eq_zero_of_lt (by omega), zero_mul]

end MetaMathlibExt
