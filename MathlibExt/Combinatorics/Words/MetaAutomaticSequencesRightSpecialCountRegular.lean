/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.RegularSequence
public import MathlibExt.Combinatorics.Words.RightSpecialFactors
import Mathlib.Data.Set.Finite.Powerset
import Mathlib.Data.Subtype
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Right-special counts of automatic binary words

Right-special factors are counted by their least starting positions. Arithmetic predicates
and quantification preserve finite multivariable kernels. For `2 ≤ k`, the fiber-count sequence
`n ↦ #{i | R n i}` of a relation with finite fibers and a finite two-variable `k`-kernel is
`k`-regular.
Bounded regular natural-valued sequences have finite kernels, giving the automaticity conclusion.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Lemma 28 (`jis-2026-26.4.1-lem-28`).
-/

namespace MetaMathlibExt

@[expose] public section

private def firstRightSpecialStarts (a : ℕ → Bool) (n : ℕ) : Set ℕ :=
  {i | InfiniteWord.factor a n i ∈ rightSpecialFactors a n ∧
    ∀ j < i, InfiniteWord.factor a n j ≠ InfiniteWord.factor a n i}

private theorem firstRightSpecialStarts_injOn (a : ℕ → Bool) (n : ℕ) :
    Set.InjOn (InfiniteWord.factor a n) (firstRightSpecialStarts a n) := by
  intro i hi j hj he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact False.elim (hj.2 i hij he)
  · exact hij
  · exact False.elim (hi.2 j hij he.symm)

private theorem count_first_starts (a : ℕ → Bool) (n : ℕ) :
    (firstRightSpecialStarts a n).ncard = (rightSpecialFactors a n).ncard := by
  classical
  have himage : InfiniteWord.factor a n '' firstRightSpecialStarts a n =
      rightSpecialFactors a n := by
    ext u
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact hi.1
    · intro hu
      obtain ⟨i, hi⟩ := hu false
      have hex : ∃ i, InfiniteWord.factor a n i = u := by
        refine ⟨i, funext fun j => ?_⟩
        simpa only [InfiniteWord.factor_apply, Fin.val_castSucc, Fin.snoc_castSucc]
          using congrFun hi j.castSucc
      refine ⟨Nat.find hex, ⟨?_, ?_⟩, Nat.find_spec hex⟩
      · rw [Nat.find_spec hex]
        exact hu
      · intro j hj he
        exact Nat.find_min hex hj (he.trans (Nat.find_spec hex))
  rw [← himage, (firstRightSpecialStarts_injOn a n).ncard_image]


private def multiKernel {d : ℕ} {B : Type*} (k : ℕ)
    (R : (Fin d → ℕ) → B) : Set ((Fin d → ℕ) → B) :=
  {S | ∃ e : ℕ, ∃ r : Fin d → ℕ, (∀ i, r i < k ^ e) ∧
    S = fun x => R (fun i => k ^ e * x i + r i)}

private theorem multiKernel_map {d : ℕ} {B C : Type*} (k : ℕ)
    (R : (Fin d → ℕ) → B) (f : B → C) (hR : (multiKernel k R).Finite) :
    (multiKernel k (fun x => f (R x))).Finite := by
  apply (hR.image (fun S x => f (S x))).subset
  rintro S ⟨e, r, hr, rfl⟩
  exact ⟨_, ⟨e, r, hr, rfl⟩, rfl⟩

private theorem multiKernel_and {d : ℕ} (k : ℕ)
    (P Q : (Fin d → ℕ) → Prop)
    (hP : (multiKernel k P).Finite) (hQ : (multiKernel k Q).Finite) :
    (multiKernel k (fun x => P x ∧ Q x)).Finite := by
  apply ((hP.prod hQ).image (fun S x => S.1 x ∧ S.2 x)).subset
  rintro S ⟨e, r, hr, rfl⟩
  exact ⟨(_, _), ⟨⟨e, r, hr, rfl⟩, ⟨e, r, hr, rfl⟩⟩, rfl⟩

private theorem multiKernel_not {d : ℕ} (k : ℕ) (P : (Fin d → ℕ) → Prop)
    (hP : (multiKernel k P).Finite) :
    (multiKernel k (fun x => ¬ P x)).Finite :=
  multiKernel_map k P Not hP

private theorem multiKernel_pair {d : ℕ} {B C : Type*} (k : ℕ)
    (P : (Fin d → ℕ) → B) (Q : (Fin d → ℕ) → C)
    (hP : (multiKernel k P).Finite) (hQ : (multiKernel k Q).Finite) :
    (multiKernel k (fun x => (P x, Q x))).Finite := by
  apply ((hP.prod hQ).image (fun S x => (S.1 x, S.2 x))).subset
  rintro S ⟨e, r, hr, rfl⟩
  exact ⟨(_, _), ⟨⟨e, r, hr, rfl⟩, ⟨e, r, hr, rfl⟩⟩, rfl⟩

private theorem multiKernel_imp {d : ℕ} (k : ℕ)
    (P Q : (Fin d → ℕ) → Prop)
    (hP : (multiKernel k P).Finite) (hQ : (multiKernel k Q).Finite) :
    (multiKernel k (fun x => P x → Q x)).Finite := by
  simpa only [not_and, not_not] using
    multiKernel_not k _ (multiKernel_and k P _ hP (multiKernel_not k Q hQ))

private theorem affine_update {d : ℕ} (b : ℕ) (x r : Fin d → ℕ)
    (j : Fin d) (y s : ℕ) :
    (fun i => b * Function.update x j y i + Function.update r j s i) =
      Function.update (fun i => b * x i + r i) j (b * y + s) := by
  classical
  funext i
  by_cases h : i = j
  · subst i
    simp
  · simp [Function.update_of_ne h]

private theorem multiKernel_exists {d : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (P : (Fin d → ℕ) → Prop) (j : Fin d) (hP : (multiKernel k P).Finite) :
    (multiKernel k (fun x => ∃ y, P (Function.update x j y))).Finite := by
  classical
  let project := fun (X : Set ((Fin d → ℕ) → Prop)) x =>
    ∃ S ∈ X, ∃ y, S (Function.update x j y)
  apply (hP.powerset.image project).subset
  rintro S ⟨e, r, hr, rfl⟩
  let X : Set ((Fin d → ℕ) → Prop) :=
    {T | ∃ s : Fin (k ^ e), T = fun x =>
      P (fun i => k ^ e * x i + Function.update r j s.val i)}
  have hX : X ⊆ multiKernel k P := by
    rintro T ⟨s, rfl⟩
    refine ⟨e, Function.update r j s.val, ?_, rfl⟩
    intro i
    by_cases h : i = j
    · subst i
      simp
    · simpa [Function.update_of_ne h] using hr i
  refine ⟨X, hX, ?_⟩
  funext x
  apply propext
  constructor
  · rintro ⟨T, ⟨s, rfl⟩, y, hy⟩
    exact ⟨k ^ e * y + s.val, by simpa only [affine_update] using hy⟩
  · rintro ⟨y, hy⟩
    have hb : 0 < k ^ e := pow_pos (by omega) e
    let s : Fin (k ^ e) := ⟨y % k ^ e, Nat.mod_lt y hb⟩
    refine ⟨_, ⟨s, rfl⟩, y / k ^ e, ?_⟩
    simpa only [affine_update, s, Nat.div_add_mod] using hy

private theorem multiKernel_lt {d : ℕ} (k : ℕ) (i j : Fin d) :
    (multiKernel k (fun x => x i < x j)).Finite := by
  apply (Set.toFinite {fun x : Fin d → ℕ => x i < x j,
    fun x : Fin d → ℕ => x i ≤ x j}).subset
  rintro S ⟨e, r, hr, rfl⟩
  by_cases h : r i < r j
  · right
    funext x
    apply propext
    change (k ^ e * x i + r i < k ^ e * x j + r j) ↔ x i ≤ x j
    rw [Nat.mul_comm (k ^ e) (x i), Nat.mul_comm (k ^ e) (x j),
      Nat.mul_add_lt_iff_of_lt (hr i) (hr j)]
    omega
  · left
    funext x
    apply propext
    change (k ^ e * x i + r i < k ^ e * x j + r j) ↔ x i < x j
    rw [Nat.mul_comm (k ^ e) (x i), Nat.mul_comm (k ^ e) (x j),
      Nat.mul_add_lt_iff_of_lt (hr i) (hr j)]
    omega

private theorem multiKernel_all {d : ℕ} (k : ℕ) (hk : 2 ≤ k)
    (P : (Fin d → ℕ) → Prop) (j : Fin d) (hP : (multiKernel k P).Finite) :
    (multiKernel k (fun x => ∀ y, P (Function.update x j y))).Finite := by
  simpa only [not_exists, not_not] using
    multiKernel_not k _ (multiKernel_exists k hk _ j (multiKernel_not k P hP))

private theorem multiKernel_sum {d : ℕ} (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) (i j : Fin d) :
    (multiKernel k (fun x => a (x i + x j))).Finite := by
  classical
  have h := (isKAutomatic_iff_isKAutomaticSequence k a).mpr ha
  have hfin : (kKernel k a).Finite := by
    have := h.2
    exact Set.toFinite _
  let cover : (ℕ → Bool) × Fin 2 → (Fin d → ℕ) → Bool :=
    fun z x => z.1 (x i + x j + z.2.val)
  apply ((hfin.prod (Set.finite_univ : (Set.univ : Set (Fin 2)).Finite)).image cover).subset
  rintro S ⟨e, r, hr, rfl⟩
  have hb : 0 < k ^ e := pow_pos (by have := ha.1; omega) e
  have hc : (r i + r j) / k ^ e < 2 := by
    rw [Nat.div_lt_iff_lt_mul hb]
    have hi := hr i
    have hj := hr j
    omega
  refine ⟨(fun n => a (k ^ e * n + (r i + r j) % k ^ e),
    ⟨(r i + r j) / k ^ e, hc⟩),
    ⟨⟨e, _, Nat.mod_lt _ hb, rfl⟩, Set.mem_univ _⟩, ?_⟩
  funext x
  apply congrArg a
  dsimp [cover]
  have hdiv := Nat.div_add_mod (r i + r j) (k ^ e)
  nlinarith

private theorem multiKernel_sum_eq {d : ℕ} (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) (i j u v : Fin d) :
    (multiKernel k (fun x => a (x i + x j) = a (x u + x v))).Finite :=
  multiKernel_map k _ (fun z : Bool × Bool => z.1 = z.2)
    (multiKernel_pair k _ _ (multiKernel_sum k a ha i j) (multiKernel_sum k a ha u v))

private def startsFormula (a : ℕ → Bool) (x : Fin 4 → ℕ) : Prop :=
  (∃ p, (∀ t, t < x 0 → a (p + t) = a (x 1 + t)) ∧
    a (p + x 0) ≠ a (x 1 + x 0)) ∧
  ∀ p, p < x 1 → ¬ (∀ t, t < x 0 → a (p + t) = a (x 1 + t))

private theorem multiKernel_starts (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) : (multiKernel k (startsFormula a)).Finite := by
  have hprefix : (multiKernel k (fun x : Fin 4 → ℕ =>
      ∀ t, t < x 0 → a (x 2 + t) = a (x 1 + t))).Finite := by
    simpa using multiKernel_all k ha.1 _ (3 : Fin 4)
      (multiKernel_imp k _ _ (multiKernel_lt k (3 : Fin 4) 0)
        (multiKernel_sum_eq k a ha (2 : Fin 4) 3 1 3))
  have hext : (multiKernel k (fun x : Fin 4 → ℕ =>
      ∃ p, (∀ t, t < x 0 → a (p + t) = a (x 1 + t)) ∧
        a (p + x 0) ≠ a (x 1 + x 0))).Finite := by
    simpa using multiKernel_exists k ha.1 _ (2 : Fin 4)
      (multiKernel_and k _ _ hprefix
        (multiKernel_not k _ (multiKernel_sum_eq k a ha (2 : Fin 4) 0 1 0)))
  have hmin : (multiKernel k (fun x : Fin 4 → ℕ =>
      ∀ p, p < x 1 → ¬ (∀ t, t < x 0 → a (p + t) = a (x 1 + t)))).Finite := by
    simpa using multiKernel_all k ha.1 _ (2 : Fin 4)
      (multiKernel_imp k _ _ (multiKernel_lt k (2 : Fin 4) 1)
        (multiKernel_not k _ hprefix))
  exact multiKernel_and k _ _ hext hmin

private def binaryKernel (k : ℕ) (R : ℕ → ℕ → Prop) : Set (ℕ → ℕ → Prop) :=
  {S | ∃ e r s : ℕ, r < k ^ e ∧ s < k ^ e ∧
    S = fun n i => R (k ^ e * n + r) (k ^ e * i + s)}

private theorem binaryKernel_starts (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) :
    (binaryKernel k (fun n i => startsFormula a ![n, i, 0, 0])).Finite := by
  apply ((multiKernel_starts k a ha).image (fun S n i => S ![n, i, 0, 0])).subset
  rintro S ⟨e, r, s, hr, hs, rfl⟩
  have hb : 0 < k ^ e := pow_pos (by have := ha.1; omega) e
  refine ⟨fun x => startsFormula a (fun j => k ^ e * x j + ![r, s, 0, 0] j),
    ⟨e, ![r, s, 0, 0], ?_, rfl⟩, ?_⟩
  · intro j
    fin_cases j <;> simp [hr, hs, hb]
  · funext n i
    simp [startsFormula]

private theorem split_fiber_count (b : ℕ) (hb : 0 < b) (P : ℕ → Prop)
    (hP : {i | P i}.Finite) :
    ({i | P i}.ncard : ℤ) =
      ∑ s : Fin b, ({i | P (b * i + s.val)}.ncard : ℤ) := by
  classical
  have hfin (s : Fin b) : {i | P (b * i + s.val)}.Finite := by
    refine Set.Finite.of_injOn (f := fun i => b * i + s.val)
      (t := {i | P i}) (fun _ hi => hi) ?_ hP
    intro i hi j hj hij
    exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel hij)
  let _ (s : Fin b) : Finite {i // P (b * i + s.val)} := (hfin s).to_subtype
  let E : {i // P i} ≃ Σ s : Fin b, {i // P (b * i + s.val)} :=
    { toFun := fun i => ⟨⟨i.val % b, Nat.mod_lt _ hb⟩,
        ⟨i.val / b, by simpa only [Nat.div_add_mod] using i.property⟩⟩
      invFun := fun z => ⟨b * z.2.val + z.1.val, z.2.property⟩
      left_inv := fun i => Subtype.ext (Nat.div_add_mod i.val b)
      right_inv := by
        rintro ⟨s, i⟩
        have hs : (b * i.val + s.val) % b = s.val := by
          simp [Nat.add_mod, Nat.mod_eq_of_lt s.isLt]
        have hi : (b * i.val + s.val) / b = i.val := by
          simp [Nat.add_div, Nat.div_eq_of_lt s.isLt, Nat.mod_eq_of_lt s.isLt, hb]
        apply Sigma.ext (Fin.ext hs)
        exact (Subtype.heq_iff_coe_eq (fun x => by simp only [hs])).mpr hi }
  have hc := Nat.card_congr E
  rw [Nat.card_sigma] at hc
  exact_mod_cast hc

private theorem binaryKernel_count_regular (k : ℕ) (hk : 2 ≤ k)
    (R : ℕ → ℕ → Prop) (hR : ∀ n, {i | R n i}.Finite)
    (hkernel : (binaryKernel k R).Finite) :
    IsKRegularSequence k (fun n => ({i | R n i}.ncard : ℤ)) := by
  classical
  let counts := fun (S : ℕ → ℕ → Prop) n => ({i | S n i}.ncard : ℤ)
  let M := Submodule.span ℤ (counts '' binaryKernel k R)
  have hM : M.FG := Submodule.fg_span (hkernel.image counts)
  refine ⟨hk, hM.of_le (Submodule.span_le.mpr ?_)⟩
  rintro f ⟨e, r, hr, rfl⟩
  have hb : 0 < k ^ e := pow_pos (by omega) e
  let S := fun (s : Fin (k ^ e)) n i => R (k ^ e * n + r) (k ^ e * i + s.val)
  have hf : (fun n => ({i | R (k ^ e * n + r) i}.ncard : ℤ)) =
      ∑ s : Fin (k ^ e), counts (S s) := by
    funext n
    simpa only [Finset.sum_apply] using
      split_fiber_count (k ^ e) hb (R (k ^ e * n + r)) (hR _)
  rw [hf]
  apply Submodule.sum_mem
  intro s hs
  apply Submodule.subset_span
  exact ⟨S s, ⟨e, r, s.val, hr, s.isLt, rfl⟩, rfl⟩


private theorem factor_eq_iff (a : ℕ → Bool) (n p i : ℕ) :
    InfiniteWord.factor a n p = InfiniteWord.factor a n i ↔
      ∀ t, t < n → a (p + t) = a (i + t) := by
  constructor
  · intro h t ht
    exact congrFun h ⟨t, ht⟩
  · intro h
    funext t
    exact h t.val t.isLt

private theorem rightSpecial_iff_opposite (a : ℕ → Bool) (n i : ℕ) :
    InfiniteWord.factor a n i ∈ rightSpecialFactors a n ↔
      ∃ p, InfiniteWord.factor a n p = InfiniteWord.factor a n i ∧
        a (p + n) ≠ a (i + n) := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := h (!a (i + n))
    refine ⟨p, funext fun t => ?_, ?_⟩
    · simpa only [InfiniteWord.factor_apply, Fin.val_castSucc, Fin.snoc_castSucc]
        using congrFun hp t.castSucc
    · have he := congrFun hp (Fin.last n)
      simp only [InfiniteWord.factor_apply, Fin.val_last, Fin.snoc_last] at he
      rw [he]
      cases a (i + n) <;> decide
  · rintro ⟨p, hp, he⟩ b
    by_cases hb : b = a (i + n)
    · subst b
      exact ⟨i, (Fin.snoc_init_self (α := fun _ => Bool)
        (InfiniteWord.factor a (n + 1) i)).symm⟩
    · have hb' : b = a (p + n) := by
        cases hi : a (i + n) <;> cases hp' : a (p + n) <;> cases b <;> simp_all
      rw [← hp, hb']
      exact ⟨p, (Fin.snoc_init_self (α := fun _ => Bool)
        (InfiniteWord.factor a (n + 1) p)).symm⟩

private theorem startsFormula_iff (a : ℕ → Bool) (n i : ℕ) :
    startsFormula a ![n, i, 0, 0] ↔ i ∈ firstRightSpecialStarts a n := by
  simp only [startsFormula, Matrix.cons_val_zero, Matrix.cons_val_one,
    firstRightSpecialStarts, Set.mem_ofPred_eq, rightSpecial_iff_opposite, ne_eq, factor_eq_iff]

private theorem first_starts_finite (a : ℕ → Bool) (n : ℕ) :
    (firstRightSpecialStarts a n).Finite :=
  Set.Finite.of_finite_image (Set.toFinite _) (firstRightSpecialStarts_injOn a n)

private theorem first_starts_regular (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) :
    IsKRegularSequence k (fun n => ((firstRightSpecialStarts a n).ncard : ℤ)) := by
  have hkernel : (binaryKernel k (fun n i => i ∈ firstRightSpecialStarts a n)).Finite := by
    simpa only [startsFormula_iff] using binaryKernel_starts k a ha
  exact binaryKernel_count_regular k ha.1 _ (first_starts_finite a) hkernel


private theorem finite_evaluations (M : Submodule ℤ (ℕ → ℤ)) (hM : M.FG) :
    ∃ s : Finset ℕ, ∀ f g : M, (∀ n ∈ s, f.val n = g.val n) → f = g := by
  classical
  let _ : Module.Finite ℤ M := Module.Finite.of_fg hM
  let ev : ℕ → M →ₗ[ℤ] ℤ := fun n => (LinearMap.proj n).comp M.subtype
  obtain ⟨t, ht, hspan⟩ :=
    (Submodule.fg_span_iff_fg_span_finset_subset (R := ℤ) (Set.range ev)).mp
      (IsNoetherian.noetherian (R := ℤ) _)
  have hidx : ∀ e : t, ∃ n, ev n = e.val := fun e => ht e.property
  choose idx hidx using hidx
  refine ⟨Finset.univ.image idx, ?_⟩
  intro f g h
  apply Subtype.ext
  funext n
  have hn : ev n ∈ Submodule.span ℤ (t : Set (M →ₗ[ℤ] ℤ)) := by
    rw [← hspan]
    exact Submodule.subset_span ⟨n, rfl⟩
  have he : ∀ e ∈ Submodule.span ℤ (t : Set (M →ₗ[ℤ] ℤ)), e f = e g := by
    intro e he
    induction he using Submodule.span_induction with
    | mem e he =>
      let e' : t := ⟨e, he⟩
      have hn := h (idx e') (Finset.mem_image.mpr ⟨e', Finset.mem_univ _, rfl⟩)
      change ev (idx e') f = ev (idx e') g at hn
      simpa only [hidx e'] using hn
    | zero => simp
    | add e e' _ _ he he' => simp only [LinearMap.add_apply, he, he']
    | smul a e _ he => simp only [LinearMap.smul_apply, he]
  exact he _ hn

private theorem finite_kernel_of_bounded_regular (k : ℕ) (f : ℕ → ℤ)
    (hf : IsKRegularSequence k f) (C : ℕ) (hC : ∀ n, 0 ≤ f n ∧ f n ≤ C) :
    (kKernel k f).Finite := by
  classical
  let M := Submodule.span ℤ (kKernel k f)
  obtain ⟨s, hs⟩ := finite_evaluations M hf.2
  let values : (ℕ → ℤ) → (s → ℤ) := fun g n => g n.val
  have hIcc : (Set.Icc (0 : ℤ) C).Finite := by
    refine Set.Finite.of_injOn (f := Int.toNat) (t := Set.Icc (0 : ℕ) C)
      ?_ ?_ (Set.finite_Icc _ _)
    · intro z hz
      change 0 ≤ z.toNat ∧ z.toNat ≤ C
      obtain ⟨hz0, hzC⟩ := hz
      omega
    · intro z hz w hw he
      obtain ⟨hz0, hzC⟩ := hz
      obtain ⟨hw0, hwC⟩ := hw
      omega
  refine Set.Finite.of_injOn (f := values) (t := Set.univ.pi fun _ : s =>
    Set.Icc (0 : ℤ) C) ?_ ?_ (Set.Finite.pi fun _ => hIcc)
  · rintro g ⟨e, r, hr, rfl⟩
    exact fun n _ => hC _
  · intro g hg h hh hgh
    have he := hs ⟨g, Submodule.subset_span hg⟩ ⟨h, Submodule.subset_span hh⟩
      (fun n hn => congrFun hgh ⟨n, hn⟩)
    exact congrArg Subtype.val he

private theorem bounded_regular_automatic (k : ℕ) (f : ℕ → ℕ)
    (hf : IsKRegularSequence k (fun n => (f n : ℤ)))
    (C : ℕ) (hC : ∀ n, f n ≤ C) :
    IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (f n)) := by
  classical
  have hfin := finite_kernel_of_bounded_regular k (fun n => (f n : ℤ)) hf C
    (fun n => ⟨Nat.cast_nonneg _, by exact_mod_cast hC n⟩)
  have himage : kKernel k (fun n => Fin.ofNat (C + 1) (f n)) ⊆
      (fun g : ℕ → ℤ => fun n => Fin.ofNat (C + 1) (g n).toNat) ''
        kKernel k (fun n => (f n : ℤ)) := by
    rintro g ⟨e, r, hr, rfl⟩
    exact ⟨fun n => (f (k ^ e * n + r) : ℤ), ⟨e, r, hr, rfl⟩, by
      simp only [Int.toNat_natCast]⟩
  exact (isKAutomatic_iff_isKAutomaticSequence k _).mp
    ⟨hf.1, (hfin.image _ |>.subset himage).to_subtype⟩

/-- **Right-special factor counts of automatic sequences are regular.** Let $k$ be a natural
number and $a$ an infinite binary word that is $k$-automatic, and for each $n$ let
$\mathrm{RS}_a(n)$ be the set of right-special factors of $a$ of length $n$. Then the integer
sequence $n \mapsto \#\mathrm{RS}_a(n)$ is $k$-regular. Moreover, for every natural number $C$
with $\#\mathrm{RS}_a(n) \le C$ for all $n$, the sequence $n \mapsto \#\mathrm{RS}_a(n)$, taken
with values in $\{0, 1, \ldots, C\}$, is $k$-automatic.

The source also states that this sequence is effectively computable from any automaton for
$a$; that algorithmic claim is not part of this statement.

Source: John M. Campbell and Benoît Cloitre, *Meta-Automatic Sequences*, Journal of
Integer Sequences 29 (2026), Article 26.4.1, Lemma 28 (`jis-2026-26.4.1-lem-28`). -/
public theorem rightSpecial_count_regular (k : ℕ) (a : ℕ → Bool)
    (ha : IsKAutomaticSequence k a) :
    IsKRegularSequence k (fun n => ((rightSpecialFactors a n).ncard : ℤ)) ∧
      ∀ C : ℕ, (∀ n, (rightSpecialFactors a n).ncard ≤ C) →
        IsKAutomaticSequence k (fun n => Fin.ofNat (C + 1) (rightSpecialFactors a n).ncard)
    := by
  have hstarts : IsKRegularSequence k (fun n => ((firstRightSpecialStarts a n).ncard : ℤ)) := by
    exact first_starts_regular k a ha
  have hregular : IsKRegularSequence k (fun n => ((rightSpecialFactors a n).ncard : ℤ)) := by
    simpa only [count_first_starts] using hstarts
  exact ⟨hregular, bounded_regular_automatic k (fun n => (rightSpecialFactors a n).ncard)
    hregular⟩

end

end MetaMathlibExt
