/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Local recovery and the Singleton-type distance bound

Reference: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
Definitions 19.2.1–19.2.2, Theorem 19.4.1 and its proof, Exercise 19.5.
-/

@[expose] public section

namespace Cslib.CodingTheory

open Finset

/-- **Local recovery at a coordinate.** A symbol at position $i$ of a block code $C$ is locally
recoverable with locality $r$ when a fixed set of at most $r$ other positions determines it:
any two words of $C$ that agree on that set agree at $i$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §19.2, Definitions 19.2.1–19.2.2, p. 380, define message-symbol and
all-symbol locality for linear codes with a distance requirement. Here the recovery condition
alone is isolated at one coordinate of any block code, using agreement on a fixed repair set. -/
def LocallyRecoverableAt {α : Type*} {n : ℕ} (C : Set (Fin n → α)) (r : ℕ) (i : Fin n) : Prop :=
  ∃ R : Finset (Fin n), i ∉ R ∧ R.card ≤ r ∧
    ∀ x ∈ C, ∀ y ∈ C, (∀ j ∈ R, x j = y j) → x i = y i

/-- **Locally recoverable linear code.** A linear code over a field is an $(r,d)$-locally
recoverable code if its minimum Hamming distance is at least $d$ and every coordinate of a
codeword is recoverable from a fixed set of at most $r$ other coordinates.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Definition 19.2.2. -/
def LinearCode.IsLocallyRecoverable {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (C : LinearCode F (Fin n)) (r d : ℕ) : Prop :=
  (d : ℕ∞) ≤ C.minDist ∧ ∀ i, LocallyRecoverableAt (C : Set (Fin n → F)) r i

/-- The greedy step in the proof of Theorem 19.4.1 of Guruswami, Rudra and Sudan:
select `(I.card - 1) / r` coordinates in `I` determined by a disjoint set of at most
`r` times as many coordinates. -/
private lemma exists_disjoint_recovery_sets {n r : ℕ} {α : Type*}
    (I : Finset (Fin n)) (C : Finset (Fin n → α)) (hr : 0 < r)
    (hrec : ∀ i ∈ I, ∃ R : Finset (Fin n), R ⊆ Finset.univ \ {i} ∧
      R.card ≤ r ∧ (R ∩ I).card ≤ r - 1 ∧
      ∀ ⦃x y : Fin n → α⦄, x ∈ C → y ∈ C → (∀ j ∈ R, x j = y j) → x i = y i) :
    ∃ S T : Finset (Fin n), Disjoint S T ∧ S ⊆ I ∧ S.card = (I.card - 1) / r ∧
      T.card ≤ r * S.card ∧
      ∀ ⦃x y : Fin n → α⦄, x ∈ C → y ∈ C → (∀ j ∈ T, x j = y j) → ∀ j ∈ S, x j = y j := by
  classical
  let determines (T S : Finset (Fin n)) : Prop :=
    ∀ ⦃x y : Fin n → α⦄, x ∈ C → y ∈ C → (∀ j ∈ T, x j = y j) → ∀ j ∈ S, x j = y j
  suffices h : ∀ k ≤ (I.card - 1) / r, ∃ S T : Finset (Fin n),
      Disjoint S T ∧ S ⊆ I ∧ S.card = k ∧ T.card ≤ r * k ∧
      (T ∩ I).card ≤ (r - 1) * k ∧ determines T S by
    obtain ⟨S, T, hd, hSI, hS, hT, -, hdet⟩ := h _ le_rfl
    exact ⟨S, T, hd, hSI, hS, by simpa only [hS] using hT, hdet⟩
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨∅, ∅, by simp, by simp, by simp, by simp, by simp,
      by intro x y hx hy hxy j hj; simp at hj⟩
  | succ k ih =>
    intro hk
    obtain ⟨S, T, hd, hSI, hS, hT, hTI, hdet⟩ := ih (by omega)
    -- At most `r * k` coordinates of `I` have been used, so another pivot is available.
    have hused : (S ∪ (T ∩ I)).card ≤ r * k := calc
      _ ≤ S.card + (T ∩ I).card := Finset.card_union_le _ _
      _ ≤ (r - 1) * k + k := by rw [hS, Nat.add_comm]; exact Nat.add_le_add_right hTI k
      _ = r * k := by rw [← Nat.succ_mul, show (r - 1).succ = r by omega]
    have hroom : r * k < I.card := by
      have hmul := (Nat.le_div_iff_mul_le hr).mp hk
      rw [Nat.succ_mul, Nat.mul_comm k r] at hmul
      omega
    obtain ⟨t, htI, ht⟩ := Finset.exists_mem_notMem_of_card_lt_card (hused.trans_lt hroom)
    have htS : t ∉ S := fun h => ht (Finset.mem_union_left _ h)
    have htT : t ∉ T := fun h => ht (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨h, htI⟩))
    obtain ⟨R, hsub, hR, hRI, hrecover⟩ := hrec t htI
    have htR : t ∉ R := fun h => (Finset.mem_sdiff.mp (hsub h)).2 (Finset.mem_singleton_self _)
    refine ⟨insert t S, T ∪ (R \ S), ?_, Finset.insert_subset htI hSI, ?_, ?_, ?_, ?_⟩
    · apply Finset.disjoint_left.mpr
      intro j hj hj'
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact (Finset.mem_union.mp hj').elim htT (fun h => htR (Finset.mem_sdiff.mp h).1)
      · exact (Finset.mem_union.mp hj').elim (Finset.disjoint_left.mp hd hj)
          (fun h => (Finset.mem_sdiff.mp h).2 hj)
    · rw [Finset.card_insert_of_notMem htS, hS]
    · rw [Nat.mul_succ]
      exact (Finset.card_union_le _ _).trans
        (Nat.add_le_add hT ((Finset.card_le_card Finset.sdiff_subset).trans hR))
    · have hsubI : (T ∪ (R \ S)) ∩ I ⊆ (T ∩ I) ∪ (R ∩ I) := by
        intro j hj
        obtain ⟨hj, hjI⟩ := Finset.mem_inter.mp hj
        rcases Finset.mem_union.mp hj with hjT | hjR
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hjT, hjI⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hjR).1, hjI⟩)
      rw [Nat.mul_succ]
      exact (Finset.card_le_card hsubI).trans ((Finset.card_union_le _ _).trans
        (Nat.add_le_add hTI hRI))
    · intro x y hx hy hxy j hj
      have hold : ∀ i ∈ S, x i = y i := hdet hx hy (fun i hi => hxy i (Finset.mem_union_left _ hi))
      rcases Finset.mem_insert.mp hj with rfl | hjS
      · apply hrecover hx hy
        intro i hi
        by_cases hiS : i ∈ S
        · exact hold i hiS
        · exact hxy i (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi, hiS⟩))
      · exact hold j hjS

private theorem recovery_meets_complement {α : Type*} [Nontrivial α] {n r : ℕ}
    (C : Finset (Fin n → α)) (I : Finset (Fin n)) (i : Fin n) (hi : i ∈ I)
    (hs : Function.Surjective (fun (x : C) (j : I) ↦ x.val j.val))
    (h : LocallyRecoverableAt (C : Set (Fin n → α)) r i) :
    ∃ R : Finset (Fin n), R ⊆ univ \ {i} ∧ R.card ≤ r ∧ (R ∩ I).card ≤ r - 1 ∧
      ∀ ⦃x y : Fin n → α⦄, x ∈ C → y ∈ C → (∀ j ∈ R, x j = y j) → x i = y i := by
  classical
  obtain ⟨R, hiR, hR, hdet⟩ := h
  obtain ⟨a, b, hab⟩ := exists_pair_ne α
  have hn : ¬ R ⊆ I := by
    intro hRI
    obtain ⟨x, hx⟩ := hs (fun _ ↦ a)
    obtain ⟨y, hy⟩ := hs (fun j ↦ if j.val = i then b else a)
    have hxy := hdet x.val x.property y.val y.property (fun j hj ↦ ?_)
    · have hx' := congrFun hx ⟨i, hi⟩
      have hy' : y.val i = b := by simpa only [ite_true] using congrFun hy ⟨i, hi⟩
      exact hab (hx'.symm.trans (hxy.trans hy'))
    · have hji : j ≠ i := fun hj' ↦ hiR (hj' ▸ hj)
      exact (congrFun hx ⟨j, hRI hj⟩).trans (by simpa [hji] using (congrFun hy ⟨j, hRI hj⟩).symm)
  have hproper : R ∩ I ⊂ R := Finset.ssubset_iff_subset_ne.mpr ⟨inter_subset_left, fun he ↦
    hn (he ▸ (inter_subset_right : R ∩ I ⊆ I))⟩
  refine ⟨R, fun j hj ↦ mem_sdiff.mpr ⟨mem_univ _, fun h ↦ hiR (mem_singleton.mp h ▸ hj)⟩,
    hR, by have := card_lt_card hproper; omega, fun {_ _} hx hy ↦ hdet _ hx _ hy⟩

/-- **Singleton-type bound for locally recoverable message symbols.** Let $C$ have length $n$
over a finite alphabet of size $q\ge2$ and minimum distance at least $d$. Suppose restriction
to $k\ge1$ specified coordinates gives a bijection with the $q^k$ possible messages, and each
of those coordinates is recoverable from at most $r\ge1$ other coordinates. Then
$d\le n-k-\lceil k/r\rceil+2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Theorem 19.4.1: its proof covers the not necessarily linear codes
of Exercise 19.5. -/
theorem messageLocality_singleton_bound {α : Type*} [Finite α] [Nontrivial α] [DecidableEq α]
    {n r d : ℕ} (hr : 0 < r) (C : Finset (Fin n → α)) (I : Finset (Fin n)) (hk : 0 < I.card)
    (hI : Function.Bijective (fun (x : C) (j : I) ↦ x.val j.val))
    (hd : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ hammingDist x y)
    (hl : ∀ i ∈ I, LocallyRecoverableAt (C : Set (Fin n → α)) r i) :
    d + I.card + I.card ⌈/⌉ r ≤ n + 2 := by
  classical
  let _ := Fintype.ofFinite α
  obtain ⟨S, T, hST, -, hS, hT, hdeterm⟩ := exists_disjoint_recovery_sets I C hr
    (fun i hi ↦ recovery_meets_complement C I i hi hI.surjective (hl i hi))
  have hTC : T ⊆ Sᶜ := fun i hi ↦ mem_compl.mpr fun hs ↦ disjoint_left.mp hST hs hi
  have cardC : Fintype.card C = Fintype.card α ^ I.card := by
    simpa using Fintype.card_of_bijective hI
  have hcompl : I.card ≤ Sᶜ.card := by
    apply (Nat.pow_le_pow_iff_right (a := Fintype.card α) Fintype.one_lt_card).mp
    rw [← cardC, ← Fintype.card_coe Sᶜ, ← Fintype.card_fun]
    apply Fintype.card_le_of_injective (fun (x : C) (j : ↥(Sᶜ)) ↦ x.val j.val)
    intro x y hxy
    apply Subtype.ext
    funext i
    by_cases hi : i ∈ S
    · exact hdeterm x.property y.property (fun j hj ↦ congrFun hxy ⟨j, hTC hj⟩) i hi
    · exact congrFun hxy ⟨i, mem_compl.mpr hi⟩
  have hTr : T.card ≤ I.card - 1 := by
    rw [hS, Nat.mul_comm] at hT
    exact hT.trans (Nat.div_mul_le_self ..)
  obtain ⟨U, hTU, hUC, hU⟩ := exists_subsuperset_card_eq hTC hTr (by omega)
  let proj (x : C) (i : U) := x.val i.val
  have hpigeon : Fintype.card (U → α) < Fintype.card C := by
    rw [cardC, Fintype.card_fun, Fintype.card_coe, hU]
    exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
  obtain ⟨x, y, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt proj hpigeon
  have hagree (i : Fin n) (hi : i ∈ S ∪ U) : x.val i = y.val i := by
    rcases mem_union.mp hi with hi | hi
    · exact hdeterm x.property y.property (fun j hj ↦ congrFun he ⟨j, hTU hj⟩) i hi
    · exact congrFun he ⟨i, hi⟩
  have hm : hammingDist x.val y.val ≤ (S ∪ U)ᶜ.card := by
    apply card_le_card
    exact fun i hi ↦ mem_compl.mpr (fun h ↦ (mem_filter.mp hi).2 (hagree i h))
  have hdis : Disjoint S U := disjoint_left.mpr fun i hi hu ↦ mem_compl.mp (hUC hu) hi
  rw [card_compl, Fintype.card_fin, card_union_of_disjoint hdis, hU, hS] at hm
  have hn : S.card + U.card ≤ n := by simpa [← card_union_of_disjoint hdis] using
    (card_le_univ (s := S ∪ U))
  have hdist := hd _ x.property _ y.property (fun h ↦ hne (Subtype.ext h))
  have hceil : I.card ⌈/⌉ r = (I.card-1) / r + 1 := by
    rw [Nat.ceilDiv_eq_add_pred_div, show I.card + r - 1 = (I.card - 1) + r by omega,
      Nat.add_div_right _ hr]
  omega

/-- Every linear code has an information set: restriction to its coordinates is bijective. -/
private lemma exists_information_set {F : Type*} [Field F] {n : ℕ}
    (C : Cslib.CodingTheory.LinearCode F (Fin n)) :
    ∃ I : Finset (Fin n), I.card = Module.finrank F C ∧
      Function.Bijective (fun (x : C) (i : I) ↦ x.val i.val) := by
  classical
  let ev (i : Fin n) : Module.Dual F C := (LinearMap.proj i).comp C.subtype
  -- Coordinate evaluations separate codewords, so they span the dual of the code.
  have hfull : Submodule.span F (Set.range ev) = ⊤ := by
    apply Submodule.span_eq_top_of_ne_zero
    intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x.val i ≠ 0 := by
      by_contra! hz
      exact hx (Subtype.ext (funext hz))
    exact ⟨ev i, ⟨i, rfl⟩, hi⟩
  obtain ⟨s, -, -, hgen, hind⟩ := exists_linearIndepOn_extension (linearIndepOn_empty F ev)
    (Set.empty_subset (Set.univ : Set (Fin n)))
  let I := s.toFinset
  have hI : (I : Set (Fin n)) = s := Set.coe_toFinset s
  have hli : LinearIndepOn F ev (I : Set (Fin n)) := hI.symm ▸ hind
  have hsp : ⊤ ≤ Submodule.span F (Set.range (fun i : I ↦ ev i.val)) := by
    rw [← hfull, Submodule.span_le]
    rw [Set.image_univ, ← hI, Set.image_eq_range] at hgen
    exact hgen
  let b : Module.Basis I F (Module.Dual F C) := Module.Basis.mk hli hsp
  -- In this basis, the canonical map into the double dual records exactly the selected coordinates.
  let e : C ≃ₗ[F] (I → F) := (Module.evalEquiv F C).trans b.dualBasis.equivFun
  refine ⟨I, by simpa using e.finrank_eq.symm, ?_⟩
  have he : (e : C → I → F) = (fun (x : C) (i : I) ↦ x.val i.val) := by
    funext x i
    change b.dualBasis.equivFun (Module.evalEquiv F C x) i = _
    rw [b.dualBasis_equivFun, Module.evalEquiv_apply, Module.Dual.eval_apply]
    exact congrArg (fun f : Module.Dual F C ↦ f x) (Module.Basis.mk_apply hli hsp i)
  exact he ▸ e.bijective

/-- **Singleton-type bound for all-symbol local recovery.** Suppose a linear code of length $n$
over a finite field has positive dimension $k$, minimum distance at least $d$, and locality
 $r\ge1$ at every coordinate. Then $d\le n-k-\lceil k/r\rceil+2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
draft dated August 26, 2025, Theorem 19.4.1, which requires recovery at the coordinates of an
information set; the all-symbol case is used here. -/
theorem LinearCode.IsLocallyRecoverable.singleton_bound {F : Type*} [Field F] [Finite F]
    [DecidableEq F] {n r d : ℕ} {C : LinearCode F (Fin n)} (h : C.IsLocallyRecoverable r d)
    (hk : 0 < Module.finrank F C) (hr : 0 < r) :
    d + Module.finrank F C + Module.finrank F C ⌈/⌉ r ≤ n + 2 := by
  classical
  let _ := Fintype.ofFinite F
  obtain ⟨I, hcard, hi⟩ := exists_information_set C
  let words := (C : Set (Fin n → F)).toFinset
  let e : words ≃ C := Equiv.subtypeEquivRight (fun _ ↦ Set.mem_toFinset)
  have hWords : (words : Set (Fin n → F)) = C := Set.coe_toFinset _
  have hI := hi.comp e.bijective
  have hb := messageLocality_singleton_bound hr words I (hcard ▸ hk) hI
    (fun x hx y hy hne ↦ by
      exact_mod_cast LinearCode.le_minDist_iff.mp h.1 x (Set.mem_toFinset.mp hx)
        y (Set.mem_toFinset.mp hy) hne)
    (fun i _ ↦ hWords.symm ▸ h.2 i)
  simpa only [hcard] using hb

end Cslib.CodingTheory
