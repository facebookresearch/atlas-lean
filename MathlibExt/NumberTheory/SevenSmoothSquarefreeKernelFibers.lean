/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.SmoothNumbers
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Squarefree parts of positive smooth integers -/

namespace MetaMathlibExt

open Nat Finset

private def oddFactors (n : ℕ) :=
  n.primeFactors.filter fun p ↦ Odd (n.factorization p)

private def core (n : ℕ) :=
  (oddFactors n).prod id

private abbrev S (X y : ℕ) :=
  Nat.smoothNumbersUpTo X (y + 1)

private abbrev fiber (X y d : ℕ) :=
  (S X y).filter fun n ↦ core n = d

private theorem mem_odd {n p : ℕ} : p ∈ oddFactors n ↔ Odd (n.factorization p) := by
  constructor
  · exact fun h ↦ (mem_filter.mp h).2
  · intro h; apply mem_filter.mpr; refine ⟨?_, h⟩
    have ne : n.factorization p ≠ 0 := by
      rintro eq; rw [eq] at h
      exact (by decide : ¬Odd (0 : ℕ)) h
    have HH := (Nat.factorization_eq_zero_iff n p).not.mp ne;
    exact Nat.mem_primeFactors.mpr (by tauto)

private theorem strip (d t : ℕ) (hd : Squarefree d) (ht : t ≠ 0) : core (d * t ^ 2) = d := by
  have e : oddFactors (d * t ^ 2) = d.primeFactors := by
    ext p;
    rw [mem_odd, Nat.factorization_mul hd.ne_zero (pow_ne_zero _ ht), Nat.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, Nat.odd_iff]
    have le := hd.natFactorization_le_one p
    have iff : d.factorization p ≠ 0 ↔ p ∈ d.primeFactors := by
      simp [Nat.factorization_eq_zero_iff, Nat.mem_primeFactors, hd.ne_zero]
    rw [← iff]; omega
  unfold core; rw [e]; exact Nat.prod_primeFactors_of_squarefree hd

private theorem shape {n : ℕ} (hn : n ≠ 0) :
    Squarefree (core n) ∧ ∃ t : ℕ, t ≠ 0 ∧ core n * t ^ 2 = n := by
  obtain ⟨d, t, _, ht, h, hd⟩ := Nat.sq_mul_squarefree_of_pos (Nat.pos_of_ne_zero hn)
  rw [mul_comm] at h; rw [← h, strip d t hd ht.ne']; exact ⟨hd, t, ht.ne', rfl⟩

private theorem square_pair {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    IsSquare (a * b) ↔ core a = core b := by
  constructor
  · intro h;
    have e : oddFactors a = oddFactors b := by
      ext p; rw [mem_odd, mem_odd]; by_cases hp : p.Prime
      · have H := Nat.isSquare_iff_even_factorization.mp h p hp
        rw [Nat.factorization_mul ha hb, Finsupp.add_apply] at H
        obtain ⟨k, hk⟩ := H; rw [Nat.odd_iff, Nat.odd_iff]; omega
      · have z (n : ℕ) : n.factorization p = 0 :=
          (Nat.factorization_eq_zero_iff _ _).mpr (Or.inl hp)
        rw [z, z]
    exact congrArg (fun f : Finset ℕ ↦ f.prod id) e
  · intro e; obtain ⟨t, _, u⟩ := (shape ha).2; obtain ⟨s, _, v⟩ := (shape hb).2
    use core a * t * s;
    calc
      a * b = (core a * t ^ 2) * (core b * s ^ 2) := congrArg₂ (· * ·) u.symm v.symm
      _ = _ := by rw [← e]; ring

private theorem fib (X y d : ℕ) (hsf : Squarefree d) (sm : d ∈ Nat.smoothNumbers (y + 1)) :
    (S ((X / d).sqrt) y).image (fun m ↦ d * m ^ 2) = fiber X y d ∧
      (fiber X y d).card = (S ((X / d).sqrt) y).card := by
  have eq : (S ((X / d).sqrt) y).image (fun m ↦ d * m ^ 2) = fiber X y d := by
    ext n; constructor
    · rintro hn; obtain ⟨m, hm, rfl⟩ := mem_image.mp hn
      obtain ⟨hl, hms⟩ := Nat.mem_smoothNumbersUpTo.mp hm
      have le :=
        (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hsf.ne_zero)).mp (Nat.le_sqrt.mp hl)
      refine
        mem_filter.mpr ⟨Nat.mem_smoothNumbersUpTo.mpr ⟨by nlinarith, ?_⟩, strip d m hsf hms.1⟩
      simpa only [pow_two] using
        Nat.mul_mem_smoothNumbers sm (Nat.mul_mem_smoothNumbers hms hms)
    · intro h; obtain ⟨hn, hd⟩ := mem_filter.mp h;
      obtain ⟨hle, hs⟩ := Nat.mem_smoothNumbersUpTo.mp hn
      obtain ⟨t, _, eq⟩ := (shape hs.1).2; rw [hd] at eq
      have ht : t ∣ n := ⟨d * t, by rw [← eq]; ring⟩
      refine
        mem_image.mpr
          ⟨t,
            Nat.mem_smoothNumbersUpTo.mpr
              ⟨Nat.le_sqrt.mpr ?_, Nat.mem_smoothNumbers_of_dvd hs ht⟩,
            eq⟩
      apply (Nat.le_div_iff_mul_le (Nat.pos_of_ne_zero hsf.ne_zero)).mpr; nlinarith
  refine ⟨eq, ?_⟩; rw [← eq]; apply Finset.card_image_of_injective; intro m n h
  have e : m ^ 2 = n ^ 2 := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hsf.ne_zero) h;
  nlinarith

private theorem bad (X y d : ℕ) (h : ¬(Squarefree d ∧ d ∈ Nat.smoothNumbers (y + 1))) :
    fiber X y d = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr; intro n hn; obtain ⟨hs, e⟩ := mem_filter.mp hn
  have hsm := (Nat.mem_smoothNumbersUpTo.mp hs).2
  obtain ⟨hsf, t, _, H⟩ := shape hsm.1
  exact h (e ▸ ⟨hsf, Nat.mem_smoothNumbers_of_dvd hsm ⟨t ^ 2, H.symm⟩⟩)

private theorem pair_count (s D : Finset ℕ) (pos : ∀ a ∈ s, a ≠ 0)
    (incl : ∀ a ∈ s, core a ∈ D) :
    ((s.powersetCard 2).filter fun u ↦ IsSquare (u.prod id)).card =
      ∑ d ∈ D, ((s.filter fun a ↦ core a = d).card).choose 2 := by
  classical
  let t (d : ℕ) := (s.filter fun n ↦ core n = d).powersetCard 2
  have eq : (s.powersetCard 2).filter (fun u ↦ IsSquare (u.prod id)) = D.biUnion t := by
    ext u; constructor
    · intro hu; obtain ⟨hh, prod⟩ := mem_filter.mp hu;
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hh
      obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp sz
      have ab := insert_subset_iff.mp sub; have ha := ab.1;
      have hb := singleton_subset_iff.mp ab.2
      have squ : IsSquare (a * b) := by simpa [ne] using prod
      have e := (square_pair (pos a ha) (pos b hb)).mp squ
      exact
        mem_biUnion.mpr
          ⟨core a, incl a ha,
            mem_powersetCard.mpr
              ⟨insert_subset_iff.mpr
                  ⟨mem_filter.mpr ⟨ha, rfl⟩,
                    singleton_subset_iff.mpr (mem_filter.mpr ⟨hb, e.symm⟩)⟩,
                card_pair ne⟩⟩
    · intro h; obtain ⟨d, _, hm⟩ := mem_biUnion.mp h
      obtain ⟨sub, sz⟩ := mem_powersetCard.mp hm
      obtain ⟨a, b, ne, rfl⟩ := card_eq_two.mp sz
      have ab := insert_subset_iff.mp sub
      obtain ⟨ha, ea⟩ := mem_filter.mp ab.1;
      obtain ⟨hb, eb⟩ := mem_filter.mp (singleton_subset_iff.mp ab.2)
      refine
        mem_filter.mpr
          ⟨mem_powersetCard.mpr
              ⟨insert_subset_iff.mpr ⟨ha, singleton_subset_iff.mpr hb⟩, card_pair ne⟩,
            ?_⟩
      simpa [ne] using (square_pair (pos a ha) (pos b hb)).mpr (ea.trans eb.symm)
  rw [eq, card_biUnion]; · simp [t]
  apply pairwiseDisjoint_iff.mpr; intro i _ j _ h
  obtain ⟨u, hu⟩ := h; obtain ⟨hi, hj⟩ := mem_inter.mp hu
  obtain ⟨si, sz⟩ := mem_powersetCard.mp hi; have sj := (mem_powersetCard.mp hj).1
  obtain ⟨a, ha⟩ := card_pos.mp (by omega : 0 < u.card)
  exact (mem_filter.mp (si ha)).2.symm.trans (mem_filter.mp (sj ha)).2

private def keys : Fin 16 → ℕ :=
  ![1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210]

private def sizes : Fin 16 → ℕ :=
  ![46, 37, 33, 27, 26, 25, 22, 19, 19, 17, 15, 14, 13, 10, 9, 6]

private theorem concrete :
    (∀ i, (fiber 10000 7 (keys i)).card = sizes i) ∧
      (S 10000 7).card = 338 ∧
        (((S 10000 7).powersetCard 2).filter fun t ↦ IsSquare (t.prod id)).card = 4284 := by
  let D := univ.image keys
  have K (n : ℕ) (hn : n ∈ S 10000 7) : core n ∈ D := by
    have sm := (Nat.mem_smoothNumbersUpTo.mp hn).2
    have sub : oddFactors n ⊆ Nat.primesBelow 8 := fun p h ↦
      Nat.primeFactors_subset_of_mem_smoothNumbers sm (mem_filter.mp h).1
    have prod := Finset.prod_dvd_prod_of_subset _ _ id sub
    have H : core n ∣ 210 :=
      prod.trans (by decide +kernel : (Nat.primesBelow 8).prod id ∣ 210)
    have le := Nat.le_of_dvd (by decide : 0 < 210) H
    exact
      (by decide +kernel : ∀ d : Fin 211, d.val ∣ 210 → d.val ∈ univ.image keys)
        ⟨core n, Nat.lt_succ_of_le le⟩ H
  have valid : ∀ i : Fin 16, Squarefree (keys i) ∧ keys i ∈ Nat.smoothNumbers 8 := by
    decide +kernel
  have eval : ∀ i : Fin 16, (S ((10000 / keys i).sqrt) 7).card = sizes i := by decide +kernel
  have H (i : Fin 16) := (fib 10000 7 (keys i) (valid i).1 (valid i).2).2.trans (eval i)
  have inj : Function.Injective keys := by decide +kernel
  have sum : (∑ d ∈ D, (fiber 10000 7 d).card) = (S 10000 7).card := by
    rw [Finset.sum_card_fiberwise_eq_card_filter, Finset.filter_true_of_mem K]
  have C := pair_count (S 10000 7) D (fun a h ↦ (Nat.mem_smoothNumbersUpTo.mp h).2.1) K
  dsimp only [D] at sum C; rw [Finset.sum_image (fun x _ y _ e ↦ inj e)] at sum C
  change _ = ∑ i, ((fiber 10000 7 (keys i)).card).choose 2 at C
  simp only [H] at sum C
  exact ⟨H, sum.symm.trans (by decide +kernel), C.trans (by decide +kernel)⟩

/-- **Squarefree-kernel fibers among seven-smooth integers**

For $n>0$ let $d(n)$ be the product of primes occurring to odd exponent in $n$. In the
$y$-smooth integers up to $X$, the fiber over a squarefree $y$-smooth $d$ is exactly the
image of $m↦dm^2$ with $m$ smooth and $m≤⌊√{⌊X/d⌋}⌋$. All other fibers are empty.
Two positive integers have square product exactly when their kernels agree. Thus fibers
of sizes $F_d$ contribute $\sum_d\binom{F_d}{2}$ unordered pairs of distinct integers.
At $X=10000,y=7$ the 16 fibers partition 338 integers and give 4284 such pairs.

Source: Andrew Granville, [Smooth numbers: computational number theory and beyond](https://dms.umontreal.ca/~andrew/PDF/msrire.pdf#page=35),
§4.5, p. 301, and §2.2, p. 276. The exact fibers and the finite counts follow from
factorization; the square-subproduct existence principle alone does not count these pairs. -/
public theorem seven_smooth_squarefree_kernel_fibers :
    let K (n : ℕ) := (n.primeFactors.filter fun p ↦ Odd (n.factorization p)).prod id
    let S (X y : ℕ) := Nat.smoothNumbersUpTo X (y + 1)
    let F (X y d : ℕ) := (S X y).filter fun n ↦ K n = d
    (∀ X y d : ℕ,
        (Squarefree d ∧ d ∈ Nat.smoothNumbers (y + 1) →
            (S ((X / d).sqrt) y).image (fun m ↦ d * m ^ 2) = F X y d ∧
              (F X y d).card = (S ((X / d).sqrt) y).card) ∧
          (¬(Squarefree d ∧ d ∈ Nat.smoothNumbers (y + 1)) → F X y d = ∅)) ∧
      (∀ a b : ℕ, a ≠ 0 → b ≠ 0 → (IsSquare (a * b) ↔ K a = K b)) ∧
        (∀ (X y : ℕ) (D : Finset ℕ),
            (∀ a ∈ S X y, K a ∈ D) →
              (((S X y).powersetCard 2).filter fun t ↦ IsSquare (t.prod id)).card =
                ∑ d ∈ D, ((F X y d).card).choose 2) ∧
          (∀ i : Fin 16,
              (F 10000 7
                    (![1, 2, 3, 5, 6, 7, 10, 14, 15, 21, 30, 35, 42, 70, 105, 210] i)).card =
                ![46, 37, 33, 27, 26, 25, 22, 19, 19, 17, 15, 14, 13, 10, 9, 6] i) ∧
            (S 10000 7).card = 338 ∧
              (((S 10000 7).powersetCard 2).filter fun t ↦ IsSquare (t.prod id)).card =
                4284 := by
  intro K S F
  refine
    ⟨fun X y d ↦ ⟨fun h ↦ fib X y d h.1 h.2, bad X y d⟩, fun _ _ ↦ square_pair, ?_, concrete⟩
  intro X y D incl; exact pair_count _ D (fun _ h ↦ (Nat.mem_smoothNumbersUpTo.mp h).2.1) incl

end MetaMathlibExt
