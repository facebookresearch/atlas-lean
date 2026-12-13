/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.CarmichaelNumber
public import Mathlib.Data.Fin.VecNotation
import Mathlib

/-! # Subproducts of eleven primes selected by the modulus 840 -/

namespace MetaMathlibExt
open Finset
private def P : Finset ℕ :=
  { 11, 13, 29, 31, 41, 43, 61, 71, 211, 281, 421 }

private theorem Pspec (p : ℕ) : p ∈ P ↔ p.Prime ∧ 8 < p ∧ p - 1 ∣ 840 := by
  have tab : ((840 : ℕ).divisors.image (· + 1)).filter (fun n ↦ n.Prime ∧ 8 < n) = P := by
    decide +kernel
  rw [← tab, mem_filter, mem_image]; constructor
  · rintro ⟨⟨v, hv, rfl⟩, hn, lt⟩; exact ⟨hn, lt, (Nat.mem_divisors.mp hv).1⟩
  · rintro ⟨hn, lt, h⟩; exact ⟨⟨p - 1, Nat.mem_divisors.mpr ⟨h, by decide⟩, by omega⟩, hn, lt⟩

private abbrev prodN (s : Finset ℕ) :=
  ∏ p ∈ s, p

private def good (s : Finset ℕ) :=
  1 < s.card ∧ ∀ p ∈ s, p - 1 ∣ prodN s - 1

private instance decGood (s : Finset ℕ) : Decidable (good s) :=
  inferInstanceAs (Decidable (1 < s.card ∧ ∀ p ∈ s, p - 1 ∣ prodN s - 1))

private theorem equivC {s : Finset ℕ} (hs : s ⊆ P) : (prodN s).IsCarmichael ↔ good s := by
  have ps (p) (h : p ∈ s) := ((Pspec p).mp (hs h)).1
  have fac := Nat.primeFactors_prod ps
  have pos : 0 < prodN s := Finset.prod_pos fun i hi ↦ (ps i hi).pos
  constructor
  · intro h; have le := h.three_le_card_primeFactors; rw [fac] at le
    exact ⟨by omega, fun p hp ↦ h.prime_sub_one_dvd (ps p hp) (dvd_prod_of_mem id hp)⟩
  · intro ⟨hn, h⟩; obtain ⟨p, hp, q, hq, _⟩ := one_lt_card.mp hn
    have lt : 2 < prodN s :=
      lt_of_lt_of_le (by have := ((Pspec p).mp (hs hp)).2.1; omega : 2 < p)
        (Nat.le_of_dvd pos (dvd_prod_of_mem id hp))
    have notPrime : ¬(prodN s).Prime := by
      intro prime; rw [prime.primeFactors] at fac
      rw [← fac, card_singleton] at hn; omega
    have sf : Squarefree (prodN s) :=
      Finset.squarefree_prod_of_pairwise_isCoprime
        (fun a ha b hb ne ↦
          Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (ps a ha) (ps b hb)).mpr ne))
        (fun a ha ↦ (ps a ha).prime.squarefree)
    exact
      Nat.isCarmichael_iff_korselt.mpr
        ⟨lt, notPrime, sf, fun q qp qd ↦
          h q (fac ▸ Nat.mem_primeFactors.mpr ⟨qp, qd, pos.ne'⟩)⟩

private abbrev selected (s : Finset ℕ) :=
  1 < s.card ∧ prodN s % 840 = 1

private def A :=
  P.powerset.filter selected

private def B :=
  P.powerset.filter good

open Classical in
private theorem same : B = P.powerset.filter (fun s ↦ (prodN s).IsCarmichael) := by
  apply filter_congr; intro s hs; exact (equivC (mem_powerset.mp hs)).symm

private theorem subsetAB : A ⊆ B := by
  intro s h; obtain ⟨hs, hn, r⟩ := mem_filter.mp h
  apply mem_filter.mpr; refine ⟨hs, hn, ?_⟩; intro p hp
  have pd := ((Pspec p).mp ((mem_powerset.mp hs) hp)).2.2
  have pos : 0 < prodN s := prod_pos fun i hi ↦ ((Pspec i).mp ((mem_powerset.mp hs) hi)).1.pos
  exact pd.trans ((Nat.modEq_iff_dvd' pos).mp (show 1 ≡ prodN s [MOD 840] from r.symm))

private def dist (s : Finset (Finset ℕ)) (k : ℕ) :=
  (s.filter (fun u ↦ u.card = k)).card

private def histogram (s : Finset ℕ) (k : ℕ) (r : ZMod 840) :=
  (s.powerset.filter (fun u ↦ u.card = k ∧ (prodN u : ZMod 840) = r)).card

private theorem recur (s : Finset ℕ) (p : ℕ) (hp : p ∉ s) (k : ℕ) (r : ZMod 840) :
    histogram (insert p s) (k + 1) r =
      histogram s (k + 1) r +
        (s.powerset.filter (fun u ↦ u.card = k ∧ (p : ZMod 840) * prodN u = r)).card := by
  let Q (u : Finset ℕ) := u.card = k + 1 ∧ (prodN u : ZMod 840) = r
  have dis : Disjoint (s.powerset.filter Q) ((s.powerset.image (insert p)).filter Q) := by
    rw [disjoint_left]; intro u hu hv;
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (mem_filter.mp hv).1
    exact hp ((mem_powerset.mp (mem_filter.mp hu).1) (mem_insert_self _ _))
  have eq :
    (s.powerset.filter (fun u ↦ Q (insert p u))) =
      s.powerset.filter (fun u ↦ u.card = k ∧ (p : ZMod 840) * prodN u = r) := by
    apply filter_congr; intro u hu; have n : p ∉ u := fun h ↦ hp ((mem_powerset.mp hu) h)
    simp [Q, card_insert_of_notMem n, prodN, prod_insert n]
  unfold histogram;
  rw [powerset_insert, filter_union, card_union_of_disjoint dis, filter_image]
  rw [show
      {u ∈ s.powerset | (insert p u).card = k + 1 ∧ (prodN (insert p u) : ZMod 840) = r} = _
      from eq]
  rw [card_image_iff.mpr]; intro a ha b hb h
  have na : p ∉ a := fun h ↦ hp ((mem_powerset.mp (mem_filter.mp ha).1) h)
  have nb : p ∉ b := fun h ↦ hp ((mem_powerset.mp (mem_filter.mp hb).1) h)
  simpa [na, nb] using congrArg (fun z : Finset ℕ ↦ z.erase p) h

/-- **Carmichael products from the eleven primes selected by the modulus 840**

Set $L=\operatorname{lcm}(1,\ldots,8)=840$. The primes $p>8$ with $p-1\mid L$ form
$P=\{11,13,29,31,41,43,61,71,211,281,421\}$. Among subsets of this finite set with
at least two elements, eleven products are one modulo $L$. By subset sizes two through
eleven their counts are $0,1,1,4,2,1,1,0,1,0$. Their extremes are $399001$ and
$2227483066124213521$. Fourteen subproducts are Carmichael: precisely $852841$,
$10877581$ and $167979421$ satisfy Korselt's criterion without being one modulo $L$.
The counts classify only subproducts of $P$; they are not counts over an integer interval.

Source: Carl Pomerance, [Carmichael numbers](https://math.dartmouth.edu/~carlp/carmsurvey.pdf#page=5),
§6, pp. 203–204. The congruence is a sufficient condition in the construction. Both
finite classes are computed at $m=8$ without any distribution hypothesis. -/
public theorem carmichael_subproducts_of_the_erdos_prime_set_at_eight :
    let P : Finset ℕ := { 11, 13, 29, 31, 41, 43, 61, 71, 211, 281, 421 }
    let n (s : Finset ℕ) := ∏ p ∈ s, p
    let A := P.powerset.filter fun s ↦ 1 < s.card ∧ n s % 840 = 1
    letI _decidableCarmichaelInProduct (s : Finset ℕ) : Decidable (n s).IsCarmichael :=
      Classical.propDecidable _
    let B := P.powerset.filter fun s ↦ (n s).IsCarmichael
    let hist (s : Finset ℕ) (k : ℕ) (r : ZMod 840) :=
      (s.powerset.filter fun u ↦ u.card = k ∧ (n u : ZMod 840) = r).card
    (Finset.Icc 1 8).lcm id = 840 ∧
      (∀ p, p ∈ P ↔ p.Prime ∧ 8 < p ∧ p - 1 ∣ 840) ∧
        (∀ (s : Finset ℕ) (p k : ℕ) (r : ZMod 840),
            p ∉ s →
              hist (insert p s) (k + 1) r =
                hist s (k + 1) r +
                  (s.powerset.filter fun u ↦ u.card = k ∧ (p : ZMod 840) * n u = r).card) ∧
          A ⊆ B ∧
            A.card = 11 ∧
              B.card = 14 ∧
                (∀ k : Fin 10,
                    (A.filter fun s ↦ s.card = k.val + 2).card =
                      ![0, 1, 1, 4, 2, 1, 1, 0, 1, 0] k) ∧
                  (B \ A).image n = { 852841, 10877581, 167979421 } ∧
                    IsLeast (↑(A.image n) : Set ℕ) 399001 ∧
                      IsGreatest (↑(A.image n) : Set ℕ) 2227483066124213521 := by
  intro primes n S C hist
  have eq : C = B := same.symm
  rw [eq];
  refine
    ⟨by decide, Pspec, fun s p k r hp ↦ recur s p hp k r, subsetAB, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change A.card = 11; decide +kernel
  · decide +kernel
  · exact
      (by decide +kernel :
        ∀ k : Fin 10, dist A (k.val + 2) = ![0, 1, 1, 4, 2, 1, 1, 0, 1, 0] k)
  · change (B \ A).image prodN = _; decide +kernel
  · exact ⟨by decide +kernel, by change ∀ z ∈ A.image prodN, 399001 ≤ z; decide +kernel⟩
  · refine ⟨by decide +kernel, ?_⟩
    change ∀ z ∈ A.image prodN, z ≤ 2227483066124213521
    decide +kernel

end MetaMathlibExt
