/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-!
# One optimal 2-regular simple stack on an odd number of vertices

For every odd natural number `n`, there is exactly one 2-regular simple stack on $[n]$ with the
largest number of arcs: $LO_0(n) = 1$.

The unique optimal stack on `2 * m + 1` vertices is the nested stack `nested m` with pairs
`(i, 2 * m - i)` for `i < m` (`nested_card`, `nested_isStructure`, `nested_succ`). Every optimal
stack is saturated (`saturated_of_card_eq`), since a new pair would need two free vertices while
only one vertex is free. Shifting the pairs of a stack that lie in an interval gives a stack on
an initial segment (`shift_image_isStructure`), hence the card bound `card_le_of_subset`. The
unique optimal stack is then forced (`eq_nested_of_card`) by induction on `m`: vertex `0` is
paired, its partner is the last vertex (otherwise the pairs strictly inside and outside are too
few), and the remaining pairs form the unique optimal stack on `2 * m + 1` vertices. The main
result is `kSaturatedCount_zero_of_odd`.

Source: P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol.
13(9) (2006), 1640–1657, Corollary 13, as stated in Guo, Jin, Sun and Weng, arXiv:2112.13087
(2021), equation (1.1).
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfOdd

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks
open Cslib.Bioinformatics.RNA.Nussinov Cslib.Bioinformatics.RNA.PartitionFunction

private def nested (m : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range m).image fun i => (i, 2 * m - i)

private theorem nested_card (m : ℕ) : (nested m).card = m := by
  have hinj : Function.Injective (fun i : ℕ => (i, 2 * m - i)) := by
    intro i j h
    exact congrArg Prod.fst h
  rw [nested, Finset.card_image_of_injective _ hinj, Finset.card_range]

private theorem nested_isStructure (m : ℕ) :
    IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate (2 * m + 1) ()) (nested m) := by
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  rw [h21]
  refine (isStructure_unit_iff _ _ _).2 ⟨?_, ?_, ?_⟩
  · intro a ha
    simp only [nested, Finset.mem_image, Finset.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    dsimp only
    omega
  · intro a ha b hb hab
    simp only [nested, Finset.mem_image, Finset.mem_range] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    have hij : i ≠ j := fun h => hab (by rw [h])
    dsimp only
    omega
  · intro a ha b hb
    simp only [nested, Finset.mem_image, Finset.mem_range] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    dsimp only
    omega

private theorem shift_image_isStructure {d L : ℕ} {Q : Finset (ℕ × ℕ)}
    (hloop : ∀ p ∈ Q, p.1 + 1 < p.2)
    (hdisj : ∀ p ∈ Q, ∀ q ∈ Q, p ≠ q → p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)
    (hnc : ∀ p ∈ Q, ∀ q ∈ Q, ¬ (p.1 < q.1 ∧ q.1 < p.2 ∧ p.2 < q.2))
    (hb : ∀ p ∈ Q, d ≤ p.1 ∧ p.2 < d + L) :
    IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate L ())
      (Q.image fun p => (p.1 - d, p.2 - d)) ∧
      (Q.image fun p => (p.1 - d, p.2 - d)).card = Q.card := by
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  have hcard : (Q.image fun p => (p.1 - d, p.2 - d)).card = Q.card := by
    apply Finset.card_image_of_injOn
    intro p hp q hq heq
    rw [Finset.mem_coe] at hp hq
    have hbp := hb p hp
    have hbq := hb q hq
    have hlp := hloop p hp
    have hlq := hloop q hq
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    dsimp only at e1 e2
    apply Prod.ext <;> omega
  refine ⟨?_, hcard⟩
  rw [h21]
  refine (isStructure_unit_iff _ _ _).2 ⟨?_, ?_, ?_⟩
  · intro r hr
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    have hlp := hloop p hp
    have hbp := hb p hp
    dsimp only
    omega
  · intro r hr s hs hrs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    have hpq : p ≠ q := fun h => hrs (by rw [h])
    have hd := hdisj p hp q hq hpq
    have hbp := hb p hp
    have hbq := hb q hq
    have hlp := hloop p hp
    have hlq := hloop q hq
    dsimp only
    omega
  · intro r hr s hs
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hs
    have hbp := hb p hp
    have hbq := hb q hq
    have hlp := hloop p hp
    have hlq := hloop q hq
    have hnc' := hnc p hp q hq
    dsimp only
    omega

private theorem card_le_of_subset {N d L : ℕ} {P Q : Finset (ℕ × ℕ)}
    (hP : IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate N ()) P)
    (hQP : Q ⊆ P) (hb : ∀ q ∈ Q, d ≤ q.1 ∧ q.2 < d + L) :
    Q.card ≤ (L + 1 - 2) / 2 := by
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  obtain ⟨h1, h2, h3⟩ := (isStructure_unit_iff _ _ _).1 hP
  rw [h21] at h1
  obtain ⟨hQ, hQcard⟩ := shift_image_isStructure
    (fun p hp => (h1 p (hQP hp)).1)
    (fun p hp q hq => h2 p (hQP hp) q (hQP hq))
    (fun p hp q hq => h3 p (hQP hp) q (hQP hq)) hb
  have hle := card_le_nussinov _ _ _ _ hQ
  have hmax := maxArcs_eq (m := 2) (by omega) L
  have hdef : maxArcs 2 L
      = nussinov (fun _ _ : Unit => True) (2 - 1) (List.replicate L ()) := rfl
  omega

private theorem saturated_of_card_eq {m : ℕ} {P : Finset (ℕ × ℕ)}
    (hP : IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate (2 * m + 1) ()) P)
    (hcard : P.card = m) :
    ∀ a ∈ Finset.range (2 * m + 1) ×ˢ Finset.range (2 * m + 1), a ∉ P →
      ¬ IsStructure (fun _ _ : Unit => True) (2 - 1)
        (List.replicate (2 * m + 1) ()) (insert a P) := by
  have h21 : (2 : ℕ) - 1 = 1 := rfl
  obtain ⟨h1, h2, h3⟩ := (isStructure_unit_iff _ _ _).1 hP
  rw [h21] at h1
  have hE : (P.biUnion fun b => ({b.1, b.2} : Finset ℕ)).card = 2 * P.card := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (g := fun _ => 2), Finset.sum_const, smul_eq_mul, mul_comm]
      intro b hb
      have hlb := (h1 b hb).1
      exact Finset.card_pair_eq_two_iff.mpr (by omega)
    · intro b hb' c hc hbc
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      have hd := h2 b hb' c hc hbc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx hx'
      omega
  intro a ha hanot hins
  obtain ⟨g1, g2, g3⟩ := (isStructure_unit_iff _ _ _).1 hins
  rw [h21] at g1
  obtain ⟨ha12, ha2lt⟩ := g1 a (Finset.mem_insert_self a P)
  have ha1lt : a.1 < 2 * m + 1 := by omega
  have hda : a.1 ≠ a.2 := by omega
  have hne : ∀ b ∈ P, a.1 ≠ b.1 ∧ a.1 ≠ b.2 ∧ a.2 ≠ b.1 ∧ a.2 ≠ b.2 := by
    intro b hbP
    have hab : a ≠ b := by
      rintro rfl
      exact hanot hbP
    exact g2 a (Finset.mem_insert_self a P) b (Finset.mem_insert_of_mem hbP) hab
  have hnotin1 : a.1 ∉ P.biUnion fun b => ({b.1, b.2} : Finset ℕ) := by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨b, hbP, hbmem⟩ := hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
    have hd := hne b hbP
    omega
  have hnotin2 : a.2 ∉ P.biUnion fun b => ({b.1, b.2} : Finset ℕ) := by
    intro hmem
    rw [Finset.mem_biUnion] at hmem
    obtain ⟨b, hbP, hbmem⟩ := hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
    have hd := hne b hbP
    omega
  have hpair : ({a.1, a.2} : Finset ℕ).card = 2 :=
    Finset.card_pair_eq_two_iff.mpr hda
  have hdisj : Disjoint ({a.1, a.2} : Finset ℕ)
      (P.biUnion fun b => ({b.1, b.2} : Finset ℕ)) := by
    rw [Finset.disjoint_left]
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hnotin1
    · exact hnotin2
  have hsub1 : ({a.1, a.2} : Finset ℕ) ⊆ Finset.range (2 * m + 1) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Finset.mem_range.mpr ha1lt
    · exact Finset.mem_range.mpr ha2lt
  have hsub2 : (P.biUnion fun b => ({b.1, b.2} : Finset ℕ))
      ⊆ Finset.range (2 * m + 1) := by
    intro x hx
    rw [Finset.mem_biUnion] at hx
    obtain ⟨b, hbP, hbmem⟩ := hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbmem
    obtain ⟨hb1, hb2⟩ := h1 b hbP
    rw [Finset.mem_range]
    omega
  have hle := Finset.card_le_card (Finset.union_subset hsub1 hsub2)
  rw [Finset.card_union_of_disjoint hdisj, hpair, hE, hcard, Finset.card_range] at hle
  omega

private theorem nested_succ (m : ℕ) :
    nested (m + 1)
      = insert (0, 2 * (m + 1)) ((nested m).image fun p => (p.1 + 1, p.2 + 1)) := by
  have hrange : Finset.range (m + 1) = insert 0 ((Finset.range m).image (· + 1)) := by
    ext i
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hi
      cases i with
      | zero => exact Or.inl rfl
      | succ j => exact Or.inr ⟨j, by omega, rfl⟩
    · rintro (rfl | ⟨j, hj, hji⟩)
      · omega
      · omega
  simp only [nested, hrange, Finset.image_insert, Finset.image_image]
  congr 1
  apply Finset.image_congr
  intro x hx
  rw [Finset.mem_coe, Finset.mem_range] at hx
  simp only [Function.comp_apply]
  congr 1
  omega

private theorem eq_nested_of_card : ∀ (m : ℕ) {P : Finset (ℕ × ℕ)},
    IsStructure (fun _ _ : Unit => True) (2 - 1) (List.replicate (2 * m + 1) ()) P →
    P.card = m → P = nested m := by
  intro m
  induction m with
  | zero =>
    intro P hP hcard
    have hempty : P = ∅ := Finset.card_eq_zero.mp hcard
    have hnest : nested 0 = ∅ := by simp [nested]
    rw [hempty, hnest]
  | succ m ih =>
    intro P hP hcard
    have h21 : (2 : ℕ) - 1 = 1 := rfl
    obtain ⟨h1, h2, h3⟩ := (isStructure_unit_iff _ _ _).1 hP
    rw [h21] at h1
    have h0 : ∃ j, (0, j) ∈ P := by
      by_contra hnone
      have hnone' : ∀ j, (0, j) ∉ P := fun j hj => hnone ⟨j, hj⟩
      have hb0 : ∀ p ∈ P, 1 ≤ p.1 ∧ p.2 < 1 + (2 * m + 2) := by
        intro p hp
        obtain ⟨h1p1, h1p2⟩ := h1 p hp
        have hp1 : p.1 ≠ 0 := by
          intro h
          have heq : p = (0, p.2) := Prod.ext h rfl
          rw [heq] at hp
          exact hnone' p.2 hp
        constructor
        · omega
        · omega
      have hle0 : P.card ≤ ((2 * m + 2) + 1 - 2) / 2 :=
        card_le_of_subset hP (fun x hx => hx) hb0
      omega
    obtain ⟨j, hj⟩ := h0
    have hj1 := (h1 (0, j) hj).1
    have hj2 := (h1 (0, j) hj).2
    have hjN : j = 2 * (m + 1) := by
      by_contra hjn
      have hdich : ∀ q ∈ P.erase (0, j), q.2 < j ∨ j < q.1 := by
        intro q hq
        rw [Finset.mem_erase] at hq
        obtain ⟨hqne, hqP⟩ := hq
        have hd := h2 q hqP (0, j) hj hqne
        have hl := h1 q hqP
        have hnc := h3 (0, j) hj q hqP
        dsimp only at hd hnc
        omega
      have hPinsub : (P.erase (0, j)).filter (fun q => q.2 < j) ⊆ P := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_erase] at hq
        exact hq.1.2
      have hPinb : ∀ q ∈ (P.erase (0, j)).filter (fun q => q.2 < j),
          1 ≤ q.1 ∧ q.2 < 1 + (j - 1) := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_erase] at hq
        obtain ⟨⟨hqne, hqP⟩, hqj⟩ := hq
        have hd := h2 q hqP (0, j) hj hqne
        dsimp only at hd
        obtain ⟨hd1, hd2, hd3, hd4⟩ := hd
        constructor
        · omega
        · omega
      have hPin : ((P.erase (0, j)).filter fun q => q.2 < j).card
          ≤ ((j - 1) + 1 - 2) / 2 :=
        card_le_of_subset hP hPinsub hPinb
      have hPoutsub : (P.erase (0, j)).filter (fun q => ¬ q.2 < j) ⊆ P := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_erase] at hq
        exact hq.1.2
      have hPoutb : ∀ q ∈ (P.erase (0, j)).filter (fun q => ¬ q.2 < j),
          j + 1 ≤ q.1 ∧ q.2 < (j + 1) + (2 * (m + 1) - j) := by
        intro q hq
        simp only [Finset.mem_filter, Finset.mem_erase] at hq
        obtain ⟨⟨hqne, hqP⟩, hqj⟩ := hq
        have hqE : q ∈ P.erase (0, j) := Finset.mem_erase.mpr ⟨hqne, hqP⟩
        have hdichq := hdich q hqE
        obtain ⟨h1q1, h1q2⟩ := h1 q hqP
        constructor
        · omega
        · omega
      have hPout : ((P.erase (0, j)).filter fun q => ¬ q.2 < j).card
          ≤ ((2 * (m + 1) - j) + 1 - 2) / 2 :=
        card_le_of_subset hP hPoutsub hPoutb
      have hpart : ((P.erase (0, j)).filter (fun q => q.2 < j)).card
          + ((P.erase (0, j)).filter (fun q => ¬ q.2 < j)).card
          = (P.erase (0, j)).card :=
        Finset.card_filter_add_card_filter_not _
      have hEcard : (P.erase (0, j)).card = m := by
        have h := Finset.card_erase_of_mem hj
        omega
      have hsum : ((j - 1) + 1 - 2) / 2 + ((2 * (m + 1) - j) + 1 - 2) / 2
          = m - 1 := by
        omega
      omega
    have hmem : (0, 2 * (m + 1)) ∈ P := by
      rw [← hjN]
      exact hj
    have hQsub : P.erase (0, 2 * (m + 1)) ⊆ P := Finset.erase_subset _ _
    have hQb : ∀ q ∈ P.erase (0, 2 * (m + 1)), 1 ≤ q.1 ∧ q.2 < 1 + (2 * m + 1) := by
      intro q hq
      simp only [Finset.mem_erase] at hq
      obtain ⟨hqne, hqP⟩ := hq
      have hd := h2 q hqP (0, 2 * (m + 1)) hmem hqne
      dsimp only at hd
      obtain ⟨hd1, hd2, hd3, hd4⟩ := hd
      obtain ⟨h1q1, h1q2⟩ := h1 q hqP
      constructor
      · omega
      · omega
    obtain ⟨hQstruct, hQcard⟩ := shift_image_isStructure
      (Q := P.erase (0, 2 * (m + 1)))
      (fun p hp => (h1 p (hQsub hp)).1)
      (fun p hp q hq => h2 p (hQsub hp) q (hQsub hq))
      (fun p hp q hq => h3 p (hQsub hp) q (hQsub hq)) hQb
    have hQcardm : (P.erase (0, 2 * (m + 1))).card = m := by
      have h := Finset.card_erase_of_mem hmem
      omega
    have hQm : ((P.erase (0, 2 * (m + 1))).image fun p => (p.1 - 1, p.2 - 1)).card
        = m := by
      omega
    have heq := ih hQstruct hQm
    have hQeq : P.erase (0, 2 * (m + 1))
        = (nested m).image (fun p => (p.1 + 1, p.2 + 1)) := by
      rw [← heq, Finset.image_image]
      have hEqOn : Set.EqOn
          ((fun p : ℕ × ℕ => (p.1 + 1, p.2 + 1)) ∘ (fun p => (p.1 - 1, p.2 - 1)))
          (fun x => x) ↑(P.erase (0, 2 * (m + 1))) := by
        intro x hx
        rw [Finset.mem_coe] at hx
        have hb1 := (hQb x hx).1
        have hl1 := (h1 x (hQsub hx)).1
        have hb2 : 1 ≤ x.2 := by omega
        have e1 : (x.1 - 1) + 1 = x.1 := Nat.sub_add_cancel hb1
        have e2 : (x.2 - 1) + 1 = x.2 := Nat.sub_add_cancel hb2
        simp only [Function.comp_apply]
        change ((x.1 - 1) + 1, (x.2 - 1) + 1) = x
        rw [e1, e2]
      have himg := Finset.image_congr hEqOn
      rw [Finset.image_id'] at himg
      exact himg.symm
    have hPinsert : P = insert (0, 2 * (m + 1)) (P.erase (0, 2 * (m + 1))) :=
      (Finset.insert_erase hmem).symm
    rw [hPinsert, hQeq, ← nested_succ]

/-- **One optimal 2-regular simple stack on an odd number of vertices.** For every odd natural
number `n`, there is exactly one 2-regular simple stack on $[n]$ with the largest number of arcs:
$LO_0(n) = 1$.

Source: P. Clote, *Combinatorics of saturated secondary structures of RNA*, J. Comput. Biol.
13(9) (2006), 1640–1657, Corollary 13, as stated in Guo, Jin, Sun and Weng, arXiv:2112.13087
(2021), equation (1.1). -/
public theorem kSaturatedCount_zero_of_odd (n : ℕ) (hn : Odd n) :
    kSaturatedCount 0 n = 1 := by
  obtain ⟨m, rfl⟩ := hn
  rw [kSaturatedCount_eq 0 (2 * m + 1) (by omega)]
  have hdiv : ((2 * m + 1 - 1) / 2 - 0) = m := by omega
  rw [hdiv]
  rw [saturatedCount, Finset.card_eq_one]
  refine ⟨nested m, ?_⟩
  ext P
  simp only [Finset.mem_filter, mem_structures, Finset.mem_singleton]
  constructor
  · rintro ⟨hP, hsat, hcard⟩
    exact eq_nested_of_card m hP hcard
  · rintro rfl
    exact ⟨nested_isStructure m,
      saturated_of_card_eq (nested_isStructure m) (nested_card m), nested_card m⟩

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksKSaturatedCountZeroOfOdd
