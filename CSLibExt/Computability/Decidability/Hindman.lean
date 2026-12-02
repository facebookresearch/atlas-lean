/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Decidability.ArithmeticalHierarchy
public import Mathlib.Combinatorics.Hindman
public import Mathlib.Data.Nat.Nth
import all CSLibExt.Computability.Decidability.Hindman.Approximation

/-!
# A computable coloring without an arithmetical Hindman solution

Yuke Liao, *A recursive coloring function without Π⁰₃ solution for Hindman's theorem*,
arXiv:2206.06859v6, Theorem 4.3 (p. 15).

The proof is promoted from this repository's FormalizedPapers formalization, module
`FormalizedPapers.Computability.Liao2023.Hindman.Unsolvability`. The statement uses
Mathlib's `Hindman.FS` on the increasing enumeration of the set and the arithmetical
hierarchy predicate `Cslib.Decidability.IsPi`.
-/

namespace Cslib.Decidability

open scoped BigOperators
open Filter

private theorem fs_iff_exists_finset_of_range {a : Stream' ℕ} {A : Set ℕ}
    (ha : StrictMono a) (hA : Set.range a = A) {n : ℕ} :
    Hindman.FS a n ↔ ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ A ∧ ∑ x ∈ F, x = n := by
  constructor
  · rw [← hA]
    intro hn
    clear hA A
    induction hn with
    | head a =>
      exact ⟨{a.head}, Finset.singleton_nonempty _, by simpa using (show a.head ∈ Set.range a from ⟨0, rfl⟩),
        Finset.sum_singleton _ _⟩
    | of_tail a n hn ih =>
      obtain ⟨F, hF, hsub, hsum⟩ := ih (fun i j hij => ha (Nat.succ_lt_succ hij))
      exact ⟨F, hF, hsub.trans (by rintro _ ⟨i, rfl⟩; exact ⟨i + 1, rfl⟩), hsum⟩
    | cons a n hn ih =>
      obtain ⟨F, hF, hsub, hsum⟩ := ih (fun i j hij => ha (Nat.succ_lt_succ hij))
      have hfresh : a.head ∉ F := by
        intro hm
        obtain ⟨i, hi⟩ := hsub hm
        exact (ne_of_gt (ha (Nat.zero_lt_succ i))) hi
      refine ⟨insert a.head F, Finset.insert_nonempty _ _, ?_, by rw [Finset.sum_insert hfresh, hsum]⟩
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨0, rfl⟩
      · obtain ⟨i, rfl⟩ := hsub hx
        exact ⟨i + 1, rfl⟩
  · rintro ⟨F, hF, hsub, rfl⟩
    let e : ℕ ↪ ℕ := ⟨a, ha.injective⟩
    let I := F.preimage e e.injective.injOn
    have hmap : I.map e = F := by
      ext x
      simp only [I, Finset.mem_map, Finset.mem_preimage]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hx
        obtain ⟨i, hi⟩ := hA ▸ (show x ∈ A from hsub hx)
        exact ⟨i, by change a i ∈ F; rwa [hi], hi⟩
    have hI : I.Nonempty := Finset.map_nonempty.mp (hmap ▸ hF)
    rw [← hmap, Finset.sum_map]
    exact Hindman.FS.finsetSum a I hI

private theorem fs_nth_iff {A : Set ℕ} (hA : A.Infinite) {n : ℕ} :
    Hindman.FS (Nat.nth (· ∈ A)) n ↔
      ∃ F : Finset ℕ, F.Nonempty ∧ (↑F : Set ℕ) ⊆ A ∧ ∑ x ∈ F, x = n :=
  fs_iff_exists_finset_of_range (Nat.nth_strictMono hA) (Nat.range_nth_of_infinite hA)

private theorem isPi_three_iff (A : Set ℕ) : IsPi 3 (· ∈ A) ↔ Pi03 A := by
  constructor
  · rintro ⟨Q, ⟨R, ⟨S, hS, hR⟩, hQ⟩, hA⟩
    obtain ⟨f, hf, hfS⟩ := ComputablePred.computable_iff.mp hS
    refine ⟨fun t => f (Nat.pair (Nat.pair (Nat.pair t.1 t.2.1) t.2.2.1) t.2.2.2), ?_, ?_⟩
    · exact hf.comp (Cslib.Decidability.computable_pair.comp
        (Cslib.Decidability.computable_pair.comp (Cslib.Decidability.computable_pair.comp Computable.fst
          (Computable.fst.comp Computable.snd))
          (Computable.fst.comp (Computable.snd.comp Computable.snd)))
        (Computable.snd.comp (Computable.snd.comp Computable.snd)))
    · intro x
      simp only [hA, hQ, hR, hfS]
  · rintro ⟨P, hP, hA⟩
    let decode (z : ℕ) : ℕ × ℕ × ℕ × ℕ :=
      (z.unpair.1.unpair.1.unpair.1, z.unpair.1.unpair.1.unpair.2,
        z.unpair.1.unpair.2, z.unpair.2)
    have hd : Computable decode := by
      exact ((Cslib.Decidability.computable_unpair_fst.comp
        (Cslib.Decidability.computable_unpair_fst.comp Cslib.Decidability.computable_unpair_fst)).pair
        ((Cslib.Decidability.computable_unpair_snd.comp
          (Cslib.Decidability.computable_unpair_fst.comp Cslib.Decidability.computable_unpair_fst)).pair
          ((Cslib.Decidability.computable_unpair_snd.comp
            Cslib.Decidability.computable_unpair_fst).pair
            Cslib.Decidability.computable_unpair_snd)))
    refine ⟨fun z => ∃ u, ∀ v, P (z.unpair.1, z.unpair.2, u, v) = true,
      ⟨fun z => ∀ v, P (z.unpair.1.unpair.1, z.unpair.1.unpair.2, z.unpair.2, v) = true,
        ⟨fun z => P (decode z) = true, ?_, ?_⟩, ?_⟩, ?_⟩
    · exact ComputablePred.computable_iff.mpr ⟨P ∘ decode, hP.comp hd, rfl⟩
    · intro x
      simp only [decode, Nat.unpair_pair]
    · intro x
      simp only [Nat.unpair_pair]
    · intro x
      change (x ∈ A) ↔ _
      simpa only [Nat.unpair_pair] using hA x

namespace HindmanColoring

attribute [local fun_prop] Primrec
attribute [local fun_prop] Primrec.id Primrec.const Primrec.fst Primrec.snd
attribute [local fun_prop] Primrec.comp Primrec.pair Primrec.succ
attribute [local fun_prop] pr_pow pr_add pr_sub pr_mod pr_max
attribute [local fun_prop] pr_lt pr_le pr_eq pr_ite pr_hi
attribute [local fun_prop] pr_lo pr_cons pr_length pr_getD pr_some
attribute [local fun_prop] pr_program pr_encode pr_evaln pr_witnessTest pr_witnessScore
attribute [local fun_prop] pr_score pr_guess pr_blockScore

private def evidence (t : ℕ × ℕ × ℕ) (n i : ℕ) : Bool :=
  decide (blockScore i n t.1 t.2.2 < t.2.1)

private noncomputable def trueEvidence (n i : ℕ) : Bool := by
  classical
  exact decide (occupied i n)

private def assignment (n y k s : ℕ) : Option ℕ := allocate (evidence (y, k, s)) n

private noncomputable def trueAssignment (n : ℕ) : Option ℕ := allocate trueEvidence n

private def threeStages : Filter (ℕ × ℕ × ℕ) := atTop.curry (atTop.curry atTop)

private theorem evidence_converges (n i : ℕ) :
    ∀ᶠ t in threeStages, evidence t n i = trueEvidence n i := by
  classical
  change ∀ᶠ y in atTop, ∀ᶠ k in atTop, ∀ᶠ s in atTop,
    evidence (y, k, s) n i = trueEvidence n i
  by_cases h : occupied i n
  · apply Filter.Eventually.of_forall
    intro y
    obtain ⟨b, hb⟩ := blockScore_bounded h y
    filter_upwards [eventually_ge_atTop (b + 1)] with k hk
    apply Filter.Eventually.of_forall
    intro s
    have hs := hb s
    simp only [evidence, trueEvidence, h, decide_true, decide_eq_true_eq]
    omega
  · filter_upwards [blockScore_unbounded h] with y hy
    apply Filter.Eventually.of_forall
    intro k
    filter_upwards [hy k] with s hs
    simp only [evidence, trueEvidence, h, decide_false, decide_eq_false_iff_not]
    omega

private theorem assignment_converges (n : ℕ) :
    ∀ᶠ y in atTop, ∀ᶠ k in atTop, ∀ᶠ s in atTop,
      assignment n y k s = trueAssignment n :=
  allocate_converges threeStages evidence trueEvidence evidence_converges n

@[local fun_prop] private theorem pr_evidence : Primrec (fun t : (ℕ × ℕ × ℕ) × ℕ × ℕ =>
    evidence t.1 t.2.1 t.2.2) := by
  unfold evidence
  exact pr_lt.comp (Primrec.pair
    (pr_blockScore.comp (Primrec.pair (by fun_prop) (Primrec.pair (by fun_prop)
      (Primrec.pair (by fun_prop) (by fun_prop))))) (by fun_prop))

@[local fun_prop] private theorem pr_assignment : Primrec (fun t : ℕ × ℕ × ℕ × ℕ =>
    assignment t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have h := pr_allocate evidence pr_evidence
  exact h.comp (by fun_prop) Primrec.fst

private theorem infinite_unbounded {A : Set ℕ} (hA : A.Infinite) (b : ℕ) :
    ∃ x ∈ A, b ≤ x := by
  by_contra h
  apply hA
  apply (Finset.range b).finite_toSet.subset
  intro x hx
  simp only [Finset.mem_coe, Finset.mem_range]
  by_contra hxb
  exact h ⟨x, hx, by omega⟩

private theorem assignment_exists {i : ℕ} (hA : (represented i).Infinite) :
    ∃ n, trueAssignment n = some i := by
  apply allocate_exists trueEvidence i
  intro b
  obtain ⟨x, hx, hlarge⟩ := infinite_unbounded hA (2 ^ (b + i + 1))
  have hx0 : 0 < x := (pow_pos _).trans_le hlarge
  have hxhi : b + i + 1 ≤ hi x := Nat.le_log_of_pow_le (by omega) hlarge
  refine ⟨hi x, by omega, by omega, ?_⟩
  classical
  simp only [trueEvidence, decide_eq_true_eq]
  exact ⟨x, ⟨hi_lower hx0, hi_upper x⟩, hx⟩

private theorem assignment_occupied {i n : ℕ} (h : trueAssignment n = some i) :
    i < n ∧ occupied i n := by
  classical
  have hh := allocate_some h
  exact ⟨hh.1, of_decide_eq_true hh.2.1⟩

private def auxiliaryRequest (n y k s : ℕ) : ℕ :=
  match assignment n y k s with
  | none => 2 ^ y
  | some i => guess i y k s

@[local fun_prop] private theorem pr_auxiliaryRequest : Primrec (fun t : ℕ × ℕ × ℕ × ℕ =>
    auxiliaryRequest t.1 t.2.1 t.2.2.1 t.2.2.2) := by
  have h := Primrec.option_casesOn (g := fun (t : ℕ × ℕ × ℕ × ℕ) i =>
    guess i t.2.1 t.2.2.1 t.2.2.2) pr_assignment
    (show Primrec (fun t : ℕ × ℕ × ℕ × ℕ => 2 ^ t.2.1) by fun_prop)
    (show Primrec (fun t : (ℕ × ℕ × ℕ × ℕ) × ℕ => guess t.2 t.1.2.1 t.1.2.2.1 t.1.2.2.2) by
      fun_prop)
  exact h.of_eq (fun t => by unfold auxiliaryRequest; cases assignment t.1 t.2.1 t.2.2.1 t.2.2.2 <;> rfl)

private theorem auxiliaryRequest_block (n y k s : ℕ) : block y (auxiliaryRequest n y k s) := by
  unfold auxiliaryRequest
  split
  · exact ⟨le_rfl, Nat.pow_lt_pow_right (by omega) (by omega)⟩
  · exact guess_block _ _ _ _

private def innerRequest (n y w : ℕ) : ℕ := auxiliaryRequest n y (lo w) (hi w)

private def paletteColor (n w : ℕ) : ℕ := requestColor (innerRequest n) (2 ^ n) w

private def outerRequest (n w : ℕ) : ℕ := 2 ^ n + paletteColor n w

private def mainColor (w : ℕ) : ℕ := requestColor outerRequest 2 w

private theorem outerRequest_block (n w : ℕ) : block n (outerRequest n w) := by
  have h := requestColor_lt (innerRequest n) (pow_pos n) w
  simp only [block, outerRequest, paletteColor, pow_succ] at *
  constructor <;> omega

@[local fun_prop] private theorem pr_innerRequest : Primrec (fun t : ℕ × ℕ × ℕ => innerRequest t.1 t.2.1 t.2.2) := by
  unfold innerRequest
  fun_prop

@[local fun_prop] private theorem pr_paletteColor : Primrec (fun t : ℕ × ℕ => paletteColor t.1 t.2) :=
  pr_requestColor innerRequest (fun n => 2 ^ n) pr_innerRequest (by fun_prop)

@[local fun_prop] private theorem pr_outerRequest : Primrec (fun t : ℕ × ℕ => outerRequest t.1 t.2) := by
  unfold outerRequest
  fun_prop

@[local fun_prop] private theorem pr_mainColor : Primrec mainColor := by
  have h := pr_requestColor (fun (_ : Unit) => outerRequest) (fun _ => 2)
    (pr_outerRequest.comp Primrec.snd) (Primrec.const 2)
  exact h.comp ((Primrec.const ()).pair Primrec.id)

private def Sparse (A : Set ℕ) : Prop :=
  (∀ x ∈ A, 0 < x) ∧
  (∀ x ∈ A, ∀ z ∈ A, hi x = hi z → x = z) ∧
  (∀ b, ∃ x ∈ A, b < lo x)

private theorem auxiliaryRequest_converges {i n : ℕ} (hn : trueAssignment n = some i)
    (hA : Sparse (represented i)) :
    ∃ Y, ∀ x ∈ represented i, Y ≤ hi x →
      ∀ᶠ k in atTop, ∀ᶠ s in atTop, auxiliaryRequest n (hi x) k s = x := by
  obtain ⟨Y, hY⟩ := (assignment_converges n).exists_forall_of_atTop
  refine ⟨Y, ?_⟩
  intro x hx hxy
  have hb : block (hi x) x := ⟨hi_lower (hA.1 x hx), hi_upper x⟩
  have hguess := guess_converges hb hx (fun z hz ha => hA.2.1 z ha x hx (hi_eq hz.1 hz.2))
  filter_upwards [hY (hi x) hxy, hguess] with k hk hkg
  filter_upwards [hk, hkg] with s hs hg
  simp only [auxiliaryRequest, hs, hn, hg]

private theorem sparse_long_chain {A : Set ℕ} (hA : Sparse A) (Q : ℕ → ℕ → ℕ → ℕ)
    (Y : ℕ) (hQ : ∀ x ∈ A, Y ≤ hi x → ∀ᶠ k in atTop, ∀ᶠ s in atTop, Q (hi x) k s = x)
    (b L : ℕ) : ∃ xs : List ℕ,
      xs.length = L ∧ (∀ x ∈ xs, x ∈ A ∧ b < lo x ∧ Y ≤ hi x) ∧
      xs.Pairwise (fun x y => hi x < lo y ∧ ∀ᶠ s in atTop, Q (hi x) (lo y) s = x) := by
  induction L generalizing b with
  | zero => exact ⟨[], rfl, by simp, by simp⟩
  | succ L ih =>
    obtain ⟨x, hx, hxb⟩ := hA.2.2 (max b Y)
    have hxy : Y ≤ hi x := by have := lo_le_hi (hA.1 x hx); omega
    obtain ⟨K, hK⟩ := (hQ x hx hxy).exists_forall_of_atTop
    obtain ⟨xs, hlen, hmem, hpair⟩ := ih (max b (max (hi x) K))
    refine ⟨x :: xs, by simp [hlen], ?_, ?_⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact ⟨hx, by omega, hxy⟩
      · obtain ⟨hzA, hzb, hzy⟩ := hmem z hz
        exact ⟨hzA, by omega, hzy⟩
    · rw [List.pairwise_cons]
      refine ⟨?_, hpair⟩
      intro z hz
      obtain ⟨hzA, hzb, hzy⟩ := hmem z hz
      exact ⟨by omega, hK (lo z) (by omega)⟩

private theorem eventually_list {α β : Type*} {l : Filter α} (xs : List β) (p : β → α → Prop)
    (h : ∀ x ∈ xs, ∀ᶠ a in l, p x a) : ∀ᶠ a in l, ∀ x ∈ xs, p x a := by
  induction xs with
  | nil => exact Filter.Eventually.of_forall (by simp)
  | cons x xs ih =>
    filter_upwards [h x (by simp), ih (fun y hy => h y (by simp [hy]))] with a hx hxs
    simpa using And.intro hx hxs

private theorem eventually_pairwise {α β : Type*} {l : Filter α} (xs : List β) (p : β → β → α → Prop)
    (h : xs.Pairwise (fun x y => ∀ᶠ a in l, p x y a)) :
    ∀ᶠ a in l, xs.Pairwise (fun x y => p x y a) := by
  induction xs with
  | nil => exact Filter.Eventually.of_forall (by simp)
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp h
    filter_upwards [eventually_list xs (p x) hhead, ih htail] with a ha hb
    exact List.pairwise_cons.mpr ⟨ha, hb⟩

private theorem mem_le_sum {xs : List ℕ} {x : ℕ} (hx : x ∈ xs) : x ≤ xs.sum := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hx
    · simp only [List.sum_cons]; omega
    · have := ih hx
      simp only [List.sum_cons]; omega

private theorem sum_pos {xs : List ℕ} {z : ℕ} (hz : 0 < z) : 0 < xs.sum + z := by omega

private theorem lo_sum_bound (xs : List ℕ) {z k : ℕ} (hz : 0 < z)
    (hx : ∀ x ∈ xs, k < lo x) (hk : k < lo z) : k < lo (xs.sum + z) := by
  have hd : 2 ^ (k + 1) ∣ xs.sum := by
    induction xs with
    | nil => exact dvd_zero _
    | cons x xs ih =>
      exact (lo_dvd_of_le (by have := hx x (by simp); omega)).add
        (ih (fun y hy => hx y (by simp [hy])))
  have := pow_dvd_le (sum_pos hz) (hd.add (lo_dvd_of_le hk))
  omega

private theorem sum_hi (xs : List ℕ) {z : ℕ} (hz : 0 < z)
    (hp : xs.Pairwise (fun x y => hi x < lo y)) (hb : ∀ x ∈ xs, hi x < lo z) :
    hi (xs.sum + z) = hi z := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
    have hlow := lo_sum_bound xs hz hhead (hb x (by simp))
    rw [List.sum_cons, Nat.add_assoc, apart_add_hi (sum_pos hz) hlow]
    exact ih htail (fun y hy => hb y (by simp [hy]))

private theorem sum_lo_cons {x z : ℕ} (xs : List ℕ) (hx : 0 < x) (hz : 0 < z)
    (hp : ∀ y ∈ xs, hi x < lo y) (hb : hi x < lo z) :
    lo ((x :: xs).sum + z) = lo x := by
  rw [List.sum_cons, Nat.add_assoc]
  exact apart_add_lo hx (lo_sum_bound xs hz hp hb)

private theorem apart_lt {x y : ℕ} (hy : 0 < y) (h : hi x < lo y) : x < y :=
  (hi_upper x).trans_le ((Nat.pow_le_pow_right (by omega) h).trans (Nat.le_of_dvd hy (lo_dvd y)))

private theorem apart_nodup (xs : List ℕ) (hx : ∀ x ∈ xs, 0 < x)
    (hp : xs.Pairwise (fun x y => hi x < lo y)) : xs.Nodup := by
  exact hp.imp_of_mem (fun {x y} hx' hy' h => ne_of_lt (apart_lt (hx y hy') h))

private theorem palette_cycle (n : ℕ) (xs : List ℕ) {z : ℕ} (hz : 0 < z)
    (hpos : ∀ x ∈ xs, 0 < x)
    (hp : xs.Pairwise (fun x y => hi x < lo y ∧ auxiliaryRequest n (hi x) (lo y) (hi z) = x))
    (hb : ∀ x ∈ xs, hi x < lo z) (hne : xs ≠ []) :
    ∃ a : ZMod (2 ^ n),
      (paletteColor n (xs.sum + z) : ZMod (2 ^ n)) = a + (xs.length - 1 : ℕ) ∧
      ∀ j < xs.length, ∃ ys : List ℕ, ys ≠ [] ∧ ys.Sublist xs ∧
        (paletteColor n (ys.sum + z) : ZMod (2 ^ n)) = a + (j : ZMod (2 ^ n)) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      refine ⟨(paletteColor n (x + z) : ZMod (2 ^ n)), by simp, ?_⟩
      intro j hj
      have : j = 0 := by simpa using hj
      subst j
      exact ⟨[x], by simp, List.Sublist.refl _, by simp⟩
    | cons y ys =>
      obtain ⟨hhead, htail⟩ := List.pairwise_cons.mp hp
      have hpTail : (y :: ys).Pairwise (fun x y => hi x < lo y) := htail.imp (fun h => h.1)
      have hposTail : ∀ t ∈ y :: ys, 0 < t := fun t ht => hpos t (by simp [ht])
      have hbTail : ∀ t ∈ y :: ys, hi t < lo z := fun t ht => hb t (by simp [ht])
      obtain ⟨a, ha, hall⟩ := ih hposTail htail hbTail (by simp)
      have hxy := hhead y (by simp)
      have hlow : lo ((y :: ys).sum + z) = lo y :=
        sum_lo_cons ys (hposTail y (by simp)) hz
          (fun t ht => (List.pairwise_cons.mp htail).1 t ht |>.1) (hbTail y (by simp))
      have hhigh := sum_hi (y :: ys) hz hpTail hbTail
      have hreq : innerRequest n (hi x) ((y :: ys).sum + z) = x := by
        simpa only [innerRequest, hlow, hhigh] using hxy.2
      have he := requestColor_edge (innerRequest n)
        (fun k w => auxiliaryRequest_block n k (lo w) (hi w)) (pow_pos n) (hi x)
        ((y :: ys).sum + z) (lo_dvd_of_le (by rw [hlow]; exact hxy.1))
      rw [hreq] at he
      change (paletteColor n ((y :: ys).sum + z + x) : ZMod (2 ^ n)) =
        (paletteColor n ((y :: ys).sum + z) : ZMod (2 ^ n)) + 1 at he
      have hcur : (paletteColor n ((x :: y :: ys).sum + z) : ZMod (2 ^ n)) =
          a + ((x :: y :: ys).length - 1 : ℕ) := by
        change (paletteColor n (x + (y :: ys).sum + z) : ZMod (2 ^ n)) = _
        rw [Nat.add_assoc, Nat.add_comm x, he, ha]
        simp only [List.length_cons, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
        ring
      refine ⟨a, hcur, ?_⟩
      intro j hj
      by_cases hj' : j < (y :: ys).length
      · obtain ⟨zs, hzs, hsub, hcol⟩ := hall j hj'
        exact ⟨zs, hzs, hsub.cons _ , hcol⟩
      · have hjlen : j = (x :: y :: ys).length - 1 := by simp only [List.length_cons] at *; omega
        exact ⟨x :: y :: ys, by simp, List.Sublist.refl _, by simpa [hjlen] using hcur⟩

private theorem sparse_palette_surjective {i n : ℕ} (hn : trueAssignment n = some i)
    (hA : Sparse (represented i)) (q : ℕ) (hq : q < 2 ^ n) :
    ∃ ys : List ℕ, ys.Nodup ∧ ys ≠ [] ∧
      (∀ x ∈ ys, x ∈ represented i ∧ n < lo x) ∧ paletteColor n ys.sum = q := by
  obtain ⟨Y, hY⟩ := auxiliaryRequest_converges hn hA
  obtain ⟨xs, hlen, hmem, hp⟩ := sparse_long_chain hA (auxiliaryRequest n) Y hY n (2 ^ n)
  have hne : xs ≠ [] := by intro he; simp [he] at hlen; have := pow_pos n; omega
  have hpos : ∀ x ∈ xs, 0 < x := fun x hx => hA.1 x (hmem x hx).1
  have hpair : xs.Pairwise (fun x y => hi x < lo y) := hp.imp (fun h => h.1)
  have hst : ∀ᶠ s in atTop,
      xs.Pairwise (fun x y => hi x < lo y ∧ auxiliaryRequest n (hi x) (lo y) s = x) :=
    eventually_pairwise xs _ (hp.imp (fun h => h.2.mono (fun s hs => ⟨h.1, hs⟩)))
  obtain ⟨S, hS⟩ := hst.exists_forall_of_atTop
  obtain ⟨z, hzA, hzbig⟩ := hA.2.2 (max (max xs.sum S) n)
  have hz0 := hA.1 z hzA
  have hb : ∀ x ∈ xs, hi x < lo z := by
    intro x hx
    have := mem_le_sum hx
    have := Nat.log_le_self 2 x
    change Nat.log 2 x < lo z
    omega
  have hsz : S ≤ hi z := by have := lo_le_hi hz0; omega
  obtain ⟨a, ha, hall⟩ := palette_cycle n xs hz0 hpos (hS _ hsz) hb hne
  let : NeZero (2 ^ n) := ⟨by have := pow_pos n; omega⟩
  let j := ((q : ZMod (2 ^ n)) - a).val
  have hj : j < xs.length := by rw [hlen]; exact ZMod.val_lt _
  obtain ⟨ys, hyne, hys, hycol⟩ := hall j hj
  have htarget : (paletteColor n (ys.sum + z) : ZMod (2 ^ n)) = (q : ZMod (2 ^ n)) := by
    rw [hycol, show (j : ZMod (2 ^ n)) = (q : ZMod (2 ^ n)) - a from ZMod.natCast_zmod_val _]
    ring
  have htargetNat : paletteColor n (ys.sum + z) = q := by
    have hc := (ZMod.natCast_eq_natCast_iff' _ _ _).mp htarget
    have hlt : paletteColor n (ys.sum + z) < 2 ^ n := requestColor_lt (innerRequest n) (pow_pos n) _
    simpa only [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hq] using hc
  refine ⟨ys ++ [z], ?_, by simp, ?_, by simpa using htargetNat⟩
  · have hnd : ys.Nodup := (apart_nodup xs hpos hpair).sublist hys
    have hnz : z ∉ ys := by
      intro hz
      have := hb z (hys.subset hz)
      have := lo_le_hi hz0
      omega
    simpa using hnd.concat hnz
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact ⟨(hmem x (hys.subset hx)).1, (hmem x (hys.subset hx)).2.1⟩
    · have : x = z := by simpa using hx
      subst x
      exact ⟨hzA, by omega⟩

private theorem list_sum_mem_fs {A : Set ℕ} (hA : A.Infinite) {xs : List ℕ}
    (hnd : xs.Nodup) (hne : xs ≠ []) (hm : ∀ x ∈ xs, x ∈ A) :
    Hindman.FS (Nat.nth (· ∈ A)) xs.sum := by
  refine (fs_nth_iff hA).mpr ⟨xs.toFinset, ?_, ?_, ?_⟩
  · cases xs with
    | nil => contradiction
    | cons x xs => exact ⟨x, by simp⟩
  · intro x hx
    exact hm x (List.mem_toFinset.mp hx)
  · simpa using List.sum_toFinset (fun x : ℕ => x) hnd

private theorem mainColor_kills_sparse {i : ℕ} (hAi : (represented i).Infinite)
    (hA : Sparse (represented i)) :
    ¬∃ b : ℕ, ∀ w, Hindman.FS (Nat.nth (· ∈ represented i)) w → mainColor w = b := by
  obtain ⟨n, hn⟩ := assignment_exists hAi
  obtain ⟨hin, x, hxb, hxA⟩ := assignment_occupied hn
  have hxn : hi x = n := hi_eq hxb.1 hxb.2
  have hq : x - 2 ^ n < 2 ^ n := by rcases hxb with ⟨hl, hu⟩; rw [pow_succ] at hu; omega
  obtain ⟨ys, hnd, hne, hmem, hcol⟩ := sparse_palette_surjective hn hA (x - 2 ^ n) hq
  have hout : outerRequest n ys.sum = x := by
    simp only [outerRequest, hcol, Nat.add_sub_of_le hxb.1]
  have hxs : x ∉ ys := by
    intro hx
    have := (hmem x hx).2
    have := lo_le_hi (hA.1 x hxA)
    omega
  have hw : Hindman.FS (Nat.nth (· ∈ represented i)) ys.sum :=
    list_sum_mem_fs hAi hnd hne (fun z hz => (hmem z hz).1)
  have hxw : Hindman.FS (Nat.nth (· ∈ represented i)) (x + ys.sum) := by
    simpa using list_sum_mem_fs hAi (List.nodup_cons.mpr ⟨hxs, hnd⟩) (by simp : x :: ys ≠ [])
      (by
        intro z hz
        rcases List.mem_cons.mp hz with rfl | hz
        · exact hxA
        · exact (hmem z hz).1)
  have hd : 2 ^ (n + 1) ∣ ys.sum := by
    apply List.dvd_sum
    intro z hz
    exact lo_dvd_of_le (hmem z hz).2
  have hchange := requestColor_edge outerRequest (fun k w => outerRequest_block k w)
    (by omega : 0 < 2) n ys.sum hd
  rw [hout, Nat.add_comm ys.sum x] at hchange
  rintro ⟨b, hb⟩
  change (mainColor (x + ys.sum) : ZMod 2) = (mainColor ys.sum : ZMod 2) + 1 at hchange
  rw [hb _ hxw, hb _ hw] at hchange
  have he : (0 : ZMod 2) = 1 := add_left_cancel ((add_zero (b : ZMod 2)).trans hchange)
  exact zero_ne_one he

private theorem singleton_mem_fs_nth {A : Set ℕ} (hA : A.Infinite) {x : ℕ} (hx : x ∈ A) :
    Hindman.FS (Nat.nth (· ∈ A)) x := by
  obtain ⟨i, rfl⟩ : x ∈ Set.range (Nat.nth (· ∈ A)) := (Nat.range_nth_of_infinite hA).symm ▸ hx
  exact Hindman.FS.singleton _ i

private theorem pair_mem_fs_nth {A : Set ℕ} (hA : A.Infinite) {x y : ℕ}
    (hx : x ∈ A) (hy : y ∈ A) (hne : x ≠ y) :
    Hindman.FS (Nat.nth (· ∈ A)) (x + y) := by
  refine (fs_nth_iff hA).mpr ⟨{x, y}, by simp, ?_, by simp [hne]⟩
  intro z hz
  have : z = x ∨ z = y := by simpa using hz
  rcases this with rfl | rfl <;> assumption

private theorem fs_nth_mono {A B : Set ℕ} (hA : A.Infinite) (hB : B.Infinite) (h : A ⊆ B)
    {x : ℕ} (hx : Hindman.FS (Nat.nth (· ∈ A)) x) : Hindman.FS (Nat.nth (· ∈ B)) x := by
  obtain ⟨F, hF, hFA, hsum⟩ := (fs_nth_iff hA).mp hx
  exact (fs_nth_iff hB).mpr ⟨F, hF, hFA.trans h, hsum⟩

private theorem hi_add_same {x y : ℕ} (hx : 0 < x) (hy : 0 < y) (h : hi x = hi y) :
    hi (x + y) = hi x + 1 := by
  have hxl := hi_lower hx
  have hyl := hi_lower hy
  have hxu := hi_upper x
  have hyu := hi_upper y
  rw [← h] at hyl hyu
  apply hi_eq
  · simp only [pow_succ] at *
    omega
  · simp only [pow_succ] at *
    omega

private theorem lo_double {x : ℕ} (hx : 0 < x) : lo (x + x) = lo x + 1 := by
  apply lo_eq (by omega)
  · rw [pow_succ', ← two_mul]
    exact Nat.mul_dvd_mul_left 2 (lo_dvd x)
  · rw [pow_succ', ← two_mul]
    intro hh
    exact lo_not_dvd hx ((Nat.mul_dvd_mul_iff_left (by omega : 0 < 2)).mp hh)

private theorem lo_add_congr {x y : ℕ} (hx : 0 < x)
    (h : x ≡ y [MOD 2 ^ (lo x + 2)]) : lo (x + y) = lo x + 1 := by
  have hc : x + y ≡ x + x [MOD 2 ^ (lo x + 2)] := (Nat.ModEq.refl x).add h.symm
  have hdouble := lo_double hx
  apply lo_eq (by omega)
  · apply (hc.dvd_iff (Nat.pow_dvd_pow 2 (by omega : lo x + 1 ≤ lo x + 2))).mpr
    simpa only [hdouble] using lo_dvd (x + x)
  · intro hh
    have hd : 2 ^ (lo x + 2) ∣ x + x :=
      (hc.dvd_iff (dvd_refl _)).mp (by simpa only [Nat.add_assoc] using hh)
    exact lo_not_dvd (by omega : 0 < x + x) (by simpa only [hdouble, Nat.add_assoc] using hd)

private theorem parity_sparse {A : Set ℕ} (hAi : A.Infinite) (hpos : ∀ x ∈ A, 0 < x)
    (hh : ∃ b, ∀ w, Hindman.FS (Nat.nth (· ∈ A)) w → hi w % 2 = b)
    (hl : ∃ b, ∀ w, Hindman.FS (Nat.nth (· ∈ A)) w → lo w % 2 = b) : Sparse A := by
  obtain ⟨a, ha⟩ := hh
  obtain ⟨b, hb⟩ := hl
  refine ⟨hpos, ?_, ?_⟩
  · intro x hx y hy hxy
    by_contra hne
    have h1 := ha x (singleton_mem_fs_nth hAi hx)
    have h2 := ha (x + y) (pair_mem_fs_nth hAi hx hy hne)
    rw [hi_add_same (hpos x hx) (hpos y hy) hxy] at h2
    omega
  · intro B
    by_contra hlarge
    have hB : ∀ x ∈ A, lo x ≤ B := by
      intro x hx
      by_contra h
      exact hlarge ⟨x, hx, by omega⟩
    apply hAi
    have himage : ((fun x => x % 2 ^ (B + 2)) '' A).Finite := by
      apply (Finset.range (2 ^ (B + 2))).finite_toSet.subset
      rintro _ ⟨x, hx, rfl⟩
      exact Finset.mem_range.mpr (Nat.mod_lt _ (pow_pos _))
    apply himage.of_finite_image
    intro x hx y hy hmod
    by_contra hne
    have hc : x ≡ y [MOD 2 ^ (lo x + 2)] :=
      (show x ≡ y [MOD 2 ^ (B + 2)] from hmod).of_dvd
        (Nat.pow_dvd_pow 2 (by have := hB x hx; omega))
    have h1 := hb x (singleton_mem_fs_nth hAi hx)
    have h2 := hb (x + y) (pair_mem_fs_nth hAi hx hy hne)
    rw [lo_add_congr (hpos x hx) hc] at h2
    omega

private def positiveMatrix (P : ℕ × ℕ × ℕ × ℕ → Bool) (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  cond (decide (t.1 = 0)) false (P t)

private theorem computable_zero_test : Computable (fun t : ℕ × ℕ × ℕ × ℕ => decide (t.1 = 0)) :=
  (pr_eq_map Primrec.fst (Primrec.const 0)).to_comp

private theorem computable_positiveMatrix (P : ℕ × ℕ × ℕ × ℕ → Bool) (hP : Computable P) :
    Computable (positiveMatrix P) :=
  Computable.cond computable_zero_test (Computable.const false) hP

private theorem positiveMatrix_iff (P : ℕ × ℕ × ℕ × ℕ → Bool) (x y u v : ℕ) :
    positiveMatrix P (x, y, u, v) = true ↔ P (x, y, u, v) = true ∧ x ≠ 0 := by
  by_cases hx : x = 0 <;> simp [positiveMatrix, hx]

private theorem Pi03_remove_zero {A : Set ℕ} (h : Pi03 A) : Pi03 (A \ {0}) := by
  obtain ⟨P, hP, hA⟩ := h
  refine ⟨positiveMatrix P, computable_positiveMatrix P hP, ?_⟩
  intro x
  simp only [Set.mem_sdiff, Set.mem_singleton_iff, hA x]
  constructor
  · rintro ⟨hx, hn⟩ y
    obtain ⟨u, hu⟩ := hx y
    exact ⟨u, fun v => (positiveMatrix_iff P x y u v).mpr ⟨hu v, hn⟩⟩
  · intro hx
    have hx' : ∀ y, ∃ u, ∀ v, P (x, y, u, v) = true ∧ x ≠ 0 := by
      simpa only [positiveMatrix_iff] using hx
    refine ⟨fun y => ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hx' y
      exact ⟨u, fun v => (hu v).1⟩
    · obtain ⟨u, hu⟩ := hx' 0
      exact (hu 0).2

private def coloring (w : ℕ) : Fin 2 × Fin 2 × Fin 2 :=
  (⟨mainColor w, requestColor_lt outerRequest (by omega) w⟩,
    ⟨hi w % 2, Nat.mod_lt _ (by omega)⟩, ⟨lo w % 2, Nat.mod_lt _ (by omega)⟩)

private theorem pr_coloring : Primrec coloring := by
  apply Primrec.pair
  · apply Primrec.fin_val_iff.mp
    exact pr_mainColor
  · apply Primrec.pair
    · apply Primrec.fin_val_iff.mp
      exact pr_mod.comp (pr_hi.pair (Primrec.const 2))
    · apply Primrec.fin_val_iff.mp
      exact pr_mod.comp (pr_lo.pair (Primrec.const 2))

private theorem coloring_kills {A : Set ℕ} (hAi : A.Infinite) (hA : Pi03 A) :
    ¬∃ b : Fin 2 × Fin 2 × Fin 2, ∀ w, Hindman.FS (Nat.nth (· ∈ A)) w → coloring w = b := by
  rintro ⟨b, hb⟩
  have hBi : (A \ {0}).Infinite := hAi.sdiff (Set.finite_singleton 0)
  obtain ⟨i, hi⟩ := represented_complete (Pi03_remove_zero hA)
  have hsub : represented i ⊆ A := by rw [hi]; exact Set.sdiff_subset
  have hpos : ∀ x ∈ represented i, 0 < x := by
    intro x hx
    rw [hi] at hx
    have hx0 : x ≠ 0 := hx.2
    omega
  have hBi' : (represented i).Infinite := hi.symm ▸ hBi
  have hs : Sparse (represented i) := parity_sparse hBi' hpos
    ⟨b.2.1.val, fun w hw => congrArg (fun c : Fin 2 × Fin 2 × Fin 2 => c.2.1.val)
      (hb w (fs_nth_mono hBi' hAi hsub hw))⟩
    ⟨b.2.2.val, fun w hw => congrArg (fun c : Fin 2 × Fin 2 × Fin 2 => c.2.2.val)
      (hb w (fs_nth_mono hBi' hAi hsub hw))⟩
  apply mainColor_kills_sparse hBi' hs
  exact ⟨b.1.val, fun w hw => congrArg (fun c : Fin 2 × Fin 2 × Fin 2 => c.1.val)
    (hb w (fs_nth_mono hBi' hAi hsub hw))⟩

end HindmanColoring

/-- There is a total computable coloring with an eight-element palette such that no infinite
`Π⁰₃` set of natural numbers has all its nonempty finite sums the same color. The sums use
distinct elements of the set, listed in increasing order by `Nat.nth`. The set may contain zero.

This is Liao's Theorem 4.3, arXiv:2206.06859v6. -/
public theorem exists_computable_coloring_no_pi_three_hindman_solution :
    ∃ c : ℕ → Fin 2 × Fin 2 × Fin 2, Computable c ∧
      ∀ A : Set ℕ, A.Infinite → IsPi 3 (· ∈ A) →
        ¬∃ b : Fin 2 × Fin 2 × Fin 2, ∀ n, Hindman.FS (Nat.nth (· ∈ A)) n → c n = b := by
  exact ⟨HindmanColoring.coloring, HindmanColoring.pr_coloring.to_comp,
    fun A hAi hA => HindmanColoring.coloring_kills hAi ((isPi_three_iff A).mp hA)⟩

end Cslib.Decidability
