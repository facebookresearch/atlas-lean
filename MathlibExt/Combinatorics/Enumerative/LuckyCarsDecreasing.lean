/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import MathlibExt.Combinatorics.Enumerative.LuckyCars
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.List.OfFn
import Mathlib.Order.Fin.Basic
import MathlibExt.Combinatorics.Enumerative.CatalanParity
import MathlibExt.Combinatorics.Enumerative.DescendingNaplesPaddedDyckWord

/-!
# Lucky spots in weakly decreasing parking functions

For a weakly decreasing parking function of length `n`, a spot `j : Fin n` is lucky exactly
when it occurs among the preferences. In the corresponding Dyck word, such a column begins with
an Up step. Removing that step, its matching Down step, and the Dyck word between them gives
an ordered pair of Dyck words; the column determines where to insert the removed segment back.
For $n \ge 1$, summing the spot counts and pairing complementary Catalan terms gives
the mean $(n+1)/2$ over all weakly decreasing parking functions of length $n$.

## References

* Steve Butler, Kimberly Hadaway, Victoria Lenius, Preston Martens, and Marshall Moats,
  *Lucky Cars and Lucky Spots in Parking Functions*, Journal of Integer Sequences 29 (2026),
  Article 26.1.1, pp. 1–18, Theorem 24 and the parking-function correspondence in Section 4,
  and Theorem 25 (pp. 16–17). The proof of Theorem 25 below uses the finite Catalan
  convolution in place of the generating-function calculation.
* Richard P. Stanley, *Catalan Numbers*, Cambridge University Press (2015), and Catherine H. Yan,
  *Parking functions*, in *Handbook of Enumerative Combinatorics*, CRC Press (2015), pp. 835–893,
  cited in Section 4 for the Catalan enumeration.
* ATLAS modules `LuckyCars` (`exists_lucky_of_preferred`, `isLuckyCar_iff_parkSpots_eq`,
  `parkSpots_injective_of_antitone`) and `DescendingNaplesPaddedDyckWord`
  (`decreasingParkingPreferenceEquivDyckWord` and the public Dyck-step height lemmas).
-/

set_option autoImplicit false

namespace MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

open MetaMathlibExt DyckStep

private abbrev Decreasing (n : ℕ) :=
  {f : Fin n → Fin n // IsParkingFunction n f ∧ Antitone f}

private abbrev Prefers {n : ℕ} (f : Decreasing n) (j : Fin n) : Prop := ∃ i, f.1 i = j

private noncomputable def luckySpotEquiv {n : ℕ} (j : Fin n) :
    (Σ i : Fin n, { f : Fin n → Fin n //
      IsParkingFunction n f ∧ Antitone f ∧ f i = j ∧ IsLuckyCar f i }) ≃
      {f : Decreasing n // Prefers f j} :=
  Equiv.ofBijective (fun x => ⟨⟨x.2.1, x.2.2.1, x.2.2.2.1⟩, x.1, x.2.2.2.2.1⟩) (by
    constructor
    · rintro ⟨i, f, hp, ha, hj, hl⟩ ⟨k, g, _, _, hgj, hgl⟩ h
      have he : f = g := congrArg (fun x : {f : Decreasing n // Prefers f j} => x.1.1) h
      subst g
      have hi := (isLuckyCar_iff_parkSpots_eq f i).mp hl
      have hk := (isLuckyCar_iff_parkSpots_eq f k).mp hgl
      have hik : i = k := parkSpots_injective_of_antitone hp ha
        ((hi.trans hj).trans (hk.trans hgj).symm)
      subst k
      rfl
    · rintro ⟨⟨f, hp, ha⟩, h⟩
      obtain ⟨i, hj, hl⟩ := exists_lucky_of_preferred ha h
      exact ⟨⟨i, f, hp, ha, hj, hl⟩, rfl⟩)

private abbrev SizedDyck (n : ℕ) := {p : DyckWord // p.semilength = n}

/-- Column `j` contains an Up step, i.e. one preceded by exactly `j` Down steps. -/
private def HasColumn (j : ℕ) (p : List DyckStep) : Prop :=
  ∃ a t, p = a ++ U :: t ∧ a.count D = j

private lemma dyck_height (p : DyckWord) : dyckStepHeight p.toList p.toList.length = 0 := by
  simp [dyckStepHeight_full_eq, p.count_U_eq_count_D]

private lemma dyck_prefix_height (p : DyckWord) (i : ℕ) : 0 ≤ dyckStepHeight p.toList i := by
  have := p.count_D_le_count_U i
  rw [dyckStepHeight_eq]
  omega

-- A walk with negative final height crosses down from its starting height. Everything before
-- that first crossing is a Dyck word. An initial Up step is paired before continuing the search.
private lemma split_negative (t : List DyckStep) (h : dyckStepHeight t t.length < 0) :
    ∃ (b : DyckWord) (c : List DyckStep), t = b.toList ++ D :: c := by
  match t with
  | [] => simp at h
  | D :: t => exact ⟨0, t, rfl⟩
  | U :: t =>
    have ht : dyckStepHeight t t.length < 0 := by
      rw [dyckStepHeight_full_cons_U] at h
      omega
    obtain ⟨b, c, hb⟩ := split_negative t ht
    have hnest : U :: t = b.nest.toList ++ c := by
      rw [hb]
      simp [DyckWord.nest, List.append_assoc]
    rw [hnest, dyckStepHeight_full_append, dyck_height, zero_add] at h
    have hlen : c.length < (U :: t).length := by rw [hnest]; simp [DyckWord.nest]; omega
    obtain ⟨b', c', hc⟩ := split_negative c h
    exact ⟨b.nest + b', c', by rw [hnest, hc]; exact (List.append_assoc ..).symm⟩
termination_by t.length

private def AtColumn (a : List DyckStep) : Prop := a = [] ∨ a.getLast? = some D

private lemma column_cut (w : List DyckStep) (j : ℕ) (hj : j ≤ w.count D) :
    ∃ a c, w = a ++ c ∧ a.count D = j ∧ AtColumn a := by
  induction w generalizing j with
  | nil =>
    have : j = 0 := by simpa using hj
    subst j
    exact ⟨[], [], rfl, rfl, Or.inl rfl⟩
  | cons s w ih =>
    cases j with
    | zero => exact ⟨[], s :: w, rfl, rfl, Or.inl rfl⟩
    | succ j =>
      cases s with
      | U =>
        obtain ⟨a, c, rfl, hcount, ha⟩ := ih (j + 1) (by simpa using hj)
        refine ⟨U :: a, c, rfl, by simpa using hcount, Or.inr ?_⟩
        cases a with
        | nil => simp at hcount
        | cons t a => simpa using ha.resolve_left (by simp)
      | D =>
        obtain ⟨a, c, rfl, hcount, ha⟩ := ih j (by simpa using hj)
        refine ⟨D :: a, c, rfl, by simpa using hcount, Or.inr ?_⟩
        cases a with
        | nil => rfl
        | cons t a => simpa using ha.resolve_left (by simp)

private lemma column_cut_with_up {j : ℕ} {w : List DyckStep} (h : HasColumn j w) :
    ∃ a c, w = a ++ U :: c ∧ a.count D = j ∧ AtColumn a := by
  obtain ⟨a', t, rfl, hj⟩ := h
  obtain ⟨a, e, rfl, ha, hb⟩ := column_cut a' j hj.ge
  have he : e.count D = 0 := by
    rw [List.count_append, ha] at hj
    omega
  rw [List.append_assoc]
  cases e with
  | nil => exact ⟨a, t, rfl, ha, hb⟩
  | cons s e =>
    cases s with
    | D => simp at he
    | U => exact ⟨a, e ++ U :: t, rfl, ha, hb⟩

private lemma column_cut_unique {a b c d : List DyckStep} (h : a ++ c = b ++ d)
    (hc : a.count D = b.count D) (ha : AtColumn a) (hb : AtColumn b) : a = b := by
  have noShort {a b c d : List DyckStep} (h : a ++ c = b ++ d)
      (hc : a.count D = b.count D) (hb : AtColumn b) : ¬ a.length < b.length := by
    intro hlt
    have he := congrArg (List.take a.length) h
    rw [List.take_left, List.take_append_of_le_length hlt.le] at he
    let e := b.drop a.length
    have hbe : a ++ e = b := by rw [he]; exact List.take_append_drop ..
    have he' : e ≠ [] := by simp [e, Nat.not_le.mpr hlt]
    have hzero : e.count D = 0 := by
      rw [← hbe, List.count_append] at hc
      omega
    have hlast := hb.resolve_left (by intro heq; simp [heq] at hlt)
    rw [← hbe, List.getLast?_append_of_ne_nil _ he'] at hlast
    obtain ⟨r, hr⟩ := List.getLast?_eq_some_iff.mp hlast
    rw [hr] at hzero
    simp at hzero
  have hl := not_lt.mp (noShort h hc hb)
  have hr := not_lt.mp (noShort h.symm hc.symm ha)
  have he := congrArg (List.take a.length) h
  rw [List.take_left, hr.antisymm hl, List.take_left] at he
  exact he

-- Prefixes of the spliced list are prefixes of the outer list with a (possibly empty)
-- prefix of the inserted word added. The displayed index skips the inserted steps.
private lemma dyckStepHeight_take_splice (a b c : List DyckStep) (i : ℕ) :
    dyckStepHeight (a ++ b ++ c) i =
      dyckStepHeight (a ++ c) (i - min (i - a.length) b.length) +
        dyckStepHeight b (i - a.length) := by
  have hindex : i - min (i - a.length) b.length - a.length = i - a.length - b.length := by omega
  have hpre : dyckStepHeight a (i - min (i - a.length) b.length) = dyckStepHeight a i := by
    by_cases hi : i ≤ a.length
    · simp [Nat.sub_eq_zero_of_le hi]
    · have h₁ : a.length ≤ i - min (i - a.length) b.length := by omega
      simp only [dyckStepHeight_eq, List.take_of_length_le h₁,
        List.take_of_length_le (show a.length ≤ i by omega)]
  simp only [List.append_assoc, dyckStepHeight_append, hindex, hpre]
  omega

private lemma dyck_of_height (w : List DyckStep) (h : dyckStepHeight w w.length = 0)
    (hp : ∀ i, 0 ≤ dyckStepHeight w i) : ∃ p : DyckWord, p.toList = w := by
  refine ⟨⟨w, ?_, ?_⟩, rfl⟩
  · rw [dyckStepHeight_full_eq] at h
    omega
  · intro i
    have hi := hp i
    rw [dyckStepHeight_eq] at hi
    omega

private lemma splice_dyck (p b : DyckWord) {a c : List DyckStep} (h : p.toList = a ++ c) :
    ∃ w : DyckWord, w.toList = a ++ b.toList ++ c := by
  apply dyck_of_height
  · simpa only [List.append_assoc, dyckStepHeight_full_append, dyck_height b, h, zero_add]
      using dyck_height p
  · intro i
    rw [dyckStepHeight_take_splice, ← h]
    exact add_nonneg (dyck_prefix_height p _) (dyck_prefix_height b _)

private lemma erase_dyck (p b : DyckWord) {a c : List DyckStep}
    (h : p.toList = a ++ b.toList ++ c) : ∃ w : DyckWord, w.toList = a ++ c := by
  apply dyck_of_height
  · simpa only [List.append_assoc, dyckStepHeight_full_append, h, dyck_height b, zero_add]
      using dyck_height p
  · intro i
    by_cases hi : i ≤ a.length
    · have hp := dyck_prefix_height p i
      rw [h] at hp
      simpa only [List.append_assoc, dyckStepHeight_append, Nat.sub_eq_zero_of_le hi,
        Nat.zero_sub, dyckStepHeight_zero, add_zero] using hp
    · have hp := dyck_prefix_height p (i + b.toList.length)
      have hb : b.toList.length ≤ i + b.toList.length - a.length := by omega
      have hzero : dyckStepHeight b.toList (i + b.toList.length - a.length) = 0 := by
        rw [dyckStepHeight_eq, List.take_of_length_le hb, ← dyckStepHeight_full_eq, dyck_height]
      rw [h, dyckStepHeight_take_splice, min_eq_right hb, Nat.add_sub_cancel, hzero, add_zero] at hp
      exact hp

private lemma nested_cut_unique {b b' : DyckWord} {c c' : List DyckStep}
    (h : b.nest.toList ++ c = b'.nest.toList ++ c') : b = b' ∧ c = c' := by
  have noShort {u v : DyckWord} {s t : List DyckStep}
      (h : u.nest.toList ++ s = v.nest.toList ++ t) :
      ¬ u.nest.toList.length < v.nest.toList.length := by
    intro hlt
    have hp := DyckWord.IsNested.nest (p := v)
    have hs : 0 < u.nest.toList.length := by simp [DyckWord.nest]
    have hn := hp.2 hs hlt
    have ht := congrArg (List.take u.nest.toList.length) h
    rw [List.take_left, List.take_append_of_le_length hlt.le] at ht
    rw [← ht, u.nest.count_U_eq_count_D] at hn
    exact (lt_irrefl _) hn
  have hl := (not_lt.mp (noShort h.symm)).antisymm (not_lt.mp (noShort h))
  have he := congrArg (List.take b.nest.toList.length) h
  rw [List.take_left, hl, List.take_left] at he
  have hb : b.nest = b'.nest := DyckWord.ext he
  refine ⟨?_, List.append_cancel_left (he ▸ h)⟩
  simpa using congrArg DyckWord.insidePart hb

private abbrev ColumnDyck (n j : ℕ) :=
  {p : SizedDyck n // HasColumn j p.1.toList}

private abbrev CatalanPairs (n j : ℕ) :=
  Σ k : Fin (n - j), SizedDyck (n - 1 - k.val) × SizedDyck k.val

private lemma splice_column_exists {n j : ℕ} (x : CatalanPairs n j) :
    ∃ (p : ColumnDyck n j) (a c : List DyckStep),
      a.count D = j ∧ AtColumn a ∧ x.2.1.1.toList = a ++ c ∧
        p.1.1.toList = a ++ x.2.2.1.nest.toList ++ c := by
  obtain ⟨k, ⟨q, hq⟩, ⟨b, hb⟩⟩ := x
  have hcol : j ≤ q.toList.count D := by
    rw [← q.semilength_eq_count_D, hq]
    have := k.isLt
    omega
  obtain ⟨a, c, hcut, ha, hbound⟩ := column_cut q.toList j hcol
  obtain ⟨p, hp⟩ := splice_dyck q b.nest hcut
  have hp' : p.semilength = n := by
    have hq' : q.semilength = a.count U + c.count U := by
      simp [DyckWord.semilength, hcut]
    have := k.isLt
    simp only [DyckWord.semilength, hp, List.count_append] at ⊢
    rw [show b.nest.toList.count U = k.val + 1 by
      change b.nest.semilength = _
      simp [hb]]
    omega
  refine ⟨⟨⟨p, hp'⟩, ⟨a, b.toList ++ D :: c, ?_, ha⟩⟩, a, c, ha, hbound, hcut, hp⟩
  simpa [DyckWord.nest, List.append_assoc] using hp

private noncomputable def spliceColumnEquiv (n j : ℕ) : CatalanPairs n j ≃ ColumnDyck n j := by
  classical
  let paste (x : CatalanPairs n j) := (splice_column_exists x).choose
  have spec (x : CatalanPairs n j) := (splice_column_exists x).choose_spec
  refine Equiv.ofBijective paste ⟨?_, ?_⟩
  · intro x y h
    obtain ⟨a, c, ha, hcol, hx, hp⟩ := spec x
    obtain ⟨a', c', ha', hcol', hy, hp'⟩ := spec y
    have he := hp.symm.trans ((congrArg (fun p : ColumnDyck n j => p.1.1.toList) h).trans hp')
    simp only [List.append_assoc] at he
    have hae := column_cut_unique he (ha.trans ha'.symm) hcol hcol'
    subst a'
    obtain ⟨hb, hc⟩ := nested_cut_unique (List.append_cancel_left he)
    subst c'
    have hk : x.1 = y.1 := Fin.ext <|
      x.2.2.2.symm.trans ((congrArg DyckWord.semilength hb).trans y.2.2.2)
    obtain ⟨k, q, b⟩ := x
    obtain ⟨k', q', b'⟩ := y
    change k = k' at hk
    subst k'
    have hh : (q, b) = (q', b') :=
      Prod.ext (Subtype.ext (DyckWord.ext (hx.trans hy.symm))) (Subtype.ext hb)
    exact congrArg (Sigma.mk k) hh
  · rintro ⟨⟨p, hp⟩, hm⟩
    obtain ⟨a, t, hcut, ha, hbound⟩ := column_cut_with_up hm
    have ht : dyckStepHeight t t.length < 0 := by
      have hbal := dyck_height p
      have hpre := dyck_prefix_height p a.length
      rw [hcut, dyckStepHeight_append, Nat.sub_self, dyckStepHeight_zero, add_zero] at hpre
      rw [hcut, dyckStepHeight_full_append, dyckStepHeight_full_cons_U] at hbal
      omega
    obtain ⟨b, c, hbc⟩ := split_negative t ht
    have hs : p.toList = a ++ b.nest.toList ++ c := by
      rw [hcut, hbc]
      simp [DyckWord.nest, List.append_assoc]
    obtain ⟨q, hq⟩ := erase_dyck p b.nest hs
    have hsum : p.semilength = q.semilength + (b.semilength + 1) := by
      simp only [DyckWord.semilength, hs, hq, List.count_append]
      rw [show b.nest.toList.count U = b.toList.count U + 1 by exact b.semilength_nest]
      omega
    have hj : j ≤ q.semilength := by rw [q.semilength_eq_count_D, hq, List.count_append, ha]; omega
    let k : Fin (n - j) := ⟨b.semilength, by omega⟩
    have hqsize : q.semilength = n - 1 - k.val := by dsimp [k]; omega
    let x : CatalanPairs n j := ⟨k, ⟨q, hqsize⟩, ⟨b, rfl⟩⟩
    obtain ⟨a', c', ha', ha'bound, houter, hinner⟩ := spec x
    have hout : a ++ c = a' ++ c' := hq.symm.trans houter
    have he := column_cut_unique hout (ha.trans ha'.symm) hbound ha'bound
    subst a'
    have hc := List.append_cancel_left hout
    subst c'
    exact ⟨x, Subtype.ext (Subtype.ext (DyckWord.ext (hinner.trans hs.symm)))⟩

/-- **Lucky spots of weakly decreasing parking functions as a Catalan convolution.** Number the
cars and spots $0, \dots, n-1$. For cars $i$ and spots $j$, let $q^d_n(i, j)$ be the number of
weakly decreasing parking functions $f$ of length $n$ (that is, $f(0) \ge f(1) \ge \dots \ge
f(n-1)$) with $f(i) = j$ in which car $i$ is lucky. Then for every spot $j$,
$$\sum_{i=0}^{n-1} q^d_n(i, j) = \sum_{k=0}^{n-j-1} C_{n-1-k} \, C_k,$$
where $C_m$ is the $m$-th Catalan number.

The left side counts the weakly decreasing parking functions in which spot $j$ is lucky, that
is, taken by a car that prefers it.

Source: Steve Butler et al., "Lucky Cars and Lucky Spots in
Parking Functions", Theorem 24. -/
public theorem card_dec_lucky_spot_eq_sum_catalan (n : ℕ)
    (j : Fin n) :
    (∑ i : Fin n, (qDec n i j : ℚ)) =
      ∑ k ∈ Finset.range (n - j.val),
        ((catalan (n - 1 - k) * catalan k : ℕ) : ℚ) := by
  have h : {f : Decreasing n // Prefers f j} ≃ ColumnDyck n j.val :=
    decreasingParkingPreferenceEquivDyckWord j
  have hcard : Nat.card {f : Decreasing n // Prefers f j} = Nat.card (CatalanPairs n j.val) :=
    Nat.card_congr (h.trans (spliceColumnEquiv n j.val).symm)
  have hdyck (m : ℕ) : Nat.card (SizedDyck m) = catalan m := by
    rw [Nat.card_eq_fintype_card, DyckWord.card_dyckWord_semilength_eq_catalan]
  calc
    _ = (Nat.card (Σ i : Fin n, { f : Fin n → Fin n //
          IsParkingFunction n f ∧ Antitone f ∧ f i = j ∧ IsLuckyCar f i }) : ℚ) := by
      rw [Nat.card_sigma, Nat.cast_sum]
      simp only [qDec_eq_card]
    _ = (Nat.card (CatalanPairs n j.val) : ℚ) := by
      rw [Nat.card_congr (luckySpotEquiv j), hcard]
    _ = _ := by
      rw [Nat.card_sigma, Nat.cast_sum]
      simp only [Nat.card_prod, hdyck]
      exact Fin.sum_univ_eq_sum_range (fun k => ((catalan (n - 1 - k) * catalan k : ℕ) : ℚ)) _

-- Count the same lucky pairs (preference map, car) by first fixing the car and then its spot.
private theorem sum_luckyCount_eq_sum_qDec (n : ℕ) :
    (∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n =>
      IsParkingFunction n f ∧ Antitone f), (luckyCount f : ℚ)) =
      ∑ j : Fin n, ∑ i : Fin n, (qDec n i j : ℚ) := by
  classical
  let P (f : Fin n → Fin n) := IsParkingFunction n f ∧ Antitone f
  let S (i : Fin n) := Finset.univ.filter fun f : Fin n → Fin n =>
    P f ∧ parkSpots f i = f i
  have hq (i j : Fin n) : qDec n i j = ((S i).filter fun f => f i = j).card := by
    rw [qDec_eq_card, Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.filter_filter]
    congr 1
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P, isLuckyCar_iff_parkSpots_eq]
    tauto
  have hsum (i : Fin n) : (∑ j : Fin n, qDec n i j) = (S i).card := by
    simp only [hq]
    simpa using Finset.sum_card_fiberwise_eq_card_filter (S i) Finset.univ (fun f => f i)
  calc
    _ = ∑ f : Fin n → Fin n, ∑ i : Fin n, if P f ∧ parkSpots f i = f i then 1 else 0 := by
      change (∑ f ∈ Finset.univ.filter P, (luckyCount f : ℚ)) = _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro f _
      rw [luckyCount_eq_card_filter, Finset.card_filter, Nat.cast_sum]
      by_cases hf : P f
      · rw [ite_eq_left (show IsParkingFunction n f ∧ Antitone f from hf)]
        simp only [hf, true_and, apply_ite, Nat.cast_one, Nat.cast_zero]
      · rw [ite_eq_right (show ¬ (IsParkingFunction n f ∧ Antitone f) from hf)]
        simp only [hf, false_and, ite_false, Finset.sum_const_zero]
    _ = ∑ i : Fin n, ((S i).card : ℚ) := by
      rw [Finset.sum_comm]
      simp only [S, Finset.card_filter, Nat.cast_sum, apply_ite, Nat.cast_one, Nat.cast_zero]
    _ = ∑ i : Fin n, ∑ j : Fin n, (qDec n i j : ℚ) := by
      simp only [← hsum, Nat.cast_sum]
    _ = _ := Finset.sum_comm

-- A term with index k occurs at precisely the n - k spots with j + k < n.
private theorem sum_range_sub_flip (n : ℕ) (a : ℕ → ℚ) :
    (∑ j : Fin n, ∑ k ∈ Finset.range (n - j.val), a k) =
      ∑ k ∈ Finset.range n, ((n - k : ℕ) : ℚ) * a k := by
  have hrange (i : ℕ) : (Finset.range n).filter (fun j => i + j < n) =
      Finset.range (n - i) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  calc
    _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range (n - j), a k :=
      Fin.sum_univ_eq_sum_range (fun j => ∑ k ∈ Finset.range (n - j), a k) n
    _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, if j + k < n then a k else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.sum_filter, hrange]
    _ = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range n, if j + k < n then a k else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [add_comm _ k, ← Finset.sum_filter, hrange, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul]

-- Pair the weights m + 1 - k and k + 1 without dividing the Catalan convolution termwise.
private theorem weighted_catalan_sum (m : ℕ) :
    2 * (∑ k ∈ Finset.range (m + 1), ((m + 1 - k : ℕ) : ℚ) *
      ((catalan (m - k) * catalan k : ℕ) : ℚ)) =
      (((m + 1 : ℕ) : ℚ) + 1) * catalan (m + 1) := by
  let a (k : ℕ) : ℚ := (catalan (m - k) * catalan k : ℕ)
  let F (k : ℕ) : ℚ := ((m + 1 - k : ℕ) : ℚ) * a k
  let G (k : ℕ) : ℚ := ((k + 1 : ℕ) : ℚ) * a k
  have hreflect : (∑ k ∈ Finset.range (m + 1), F k) = ∑ k ∈ Finset.range (m + 1), G k := by
    rw [← Finset.sum_range_reflect F (m + 1)]
    apply Finset.sum_congr rfl
    intro k hk
    have hk' : k ≤ m := by have := Finset.mem_range.mp hk; omega
    dsimp only [F, G, a]
    rw [show m + 1 - 1 - k = m - k by omega,
      show m + 1 - (m - k) = k + 1 by omega,
      show m - (m - k) = k by omega, mul_comm (catalan k)]
  have hsum : (∑ k ∈ Finset.range (m + 1), a k) = (catalan (m + 1) : ℚ) := by
    rw [catalan_succ m, Nat.cast_sum, Fin.sum_univ_eq_sum_range
      (fun k => ((catalan k * catalan (m - k) : ℕ) : ℚ)) (m + 1)]
    apply Finset.sum_congr rfl
    intro k _
    simp only [a, mul_comm]
  change 2 * (∑ k ∈ Finset.range (m + 1), F k) = _
  calc
    _ = (∑ k ∈ Finset.range (m + 1), F k) + ∑ k ∈ Finset.range (m + 1), G k := by
      rw [two_mul, ← hreflect]
    _ = ((m + 1 : ℕ) + 1 : ℚ) * ∑ k ∈ Finset.range (m + 1), a k := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' : k ≤ m + 1 := (Finset.mem_range.mp hk).le
      dsimp only [F, G]
      rw [← add_mul, ← Nat.cast_add, show m + 1 - k + (k + 1) = m + 1 + 1 by omega]
      simp only [Nat.cast_add, Nat.cast_one]
    _ = _ := by rw [hsum]

/-- **Expected number of lucky cars in weakly decreasing parking functions.** For $n \ge 1$, the
sum of the numbers of lucky cars over all weakly decreasing parking functions $f$ of length $n$
(those with $f(0) \ge f(1) \ge \dots \ge f(n-1)$), divided by the Catalan number $C_n$, equals
$\frac{n+1}{2}$.

There are $C_n$ weakly decreasing parking functions of length $n$, so this is the expected number
of lucky cars, which equals the expected number of lucky spots.

Source: Steve Butler et al., "Lucky Cars and Lucky Spots in
Parking Functions", Theorem 25. -/
public theorem expected_lucky_dec (n : ℕ) (hn : 1 ≤ n) :
    ((∑ f ∈ Finset.univ.filter (fun f : Fin n → Fin n =>
        IsParkingFunction n f ∧ Antitone f),
      (luckyCount f : ℚ)) / (catalan n : ℚ)) =
      ((n : ℚ) + 1) / 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [sum_luckyCount_eq_sum_qDec]
  simp_rw [card_dec_lucky_spot_eq_sum_catalan]
  rw [sum_range_sub_flip]
  apply (div_eq_iff (by exact_mod_cast catalan_ne_zero (m + 1))).2
  rw [div_mul_eq_mul_div, eq_div_iff (by norm_num : (2 : ℚ) ≠ 0), mul_comm _ (2 : ℚ)]
  simpa only [Nat.succ_eq_add_one, Nat.add_sub_cancel] using weighted_catalan_sum m

end MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted
