/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.PrimeFin
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Data.Rat.Cast.Order
import Mathlib

/-! # Five quadratics with identical small-prime obstructions and different prime counts -/

namespace MetaMathlibExt
open Finset
set_option maxRecDepth 32768
private def primes : Finset ℕ :=
  { 3, 5, 7, 11, 13 }

private def f (a n : ℕ) : ℕ :=
  n ^ 2 + n + a

private def clean (a : ℕ) : Prop :=
  ∀ p ∈ primes, ∀ n : ℕ, ¬p ∣ f a n

private def good : Fin 5 → ℕ :=
  ![17, 41, 437, 587, 941]

private def heights : Fin 4 → ℕ :=
  ![40, 100, 200, 400]

private def sizeP (a h : ℕ) : ℕ :=
  ((range h).filter (fun n ↦ (f a n).Prime)).card

private def c : Fin 4 → Fin 5 → ℕ :=
  ![![31, 40, 27, 28, 30], ![60, 86, 56, 61, 63], ![105, 156, 97, 109, 115],
    ![175, 270, 168, 210, 207]]

private def stopAt : Fin 5 → ℕ :=
  ![16, 40, 0, 1, 1]

private def test (a : ℕ) :=
  decide (∀ p ∈ primes, ∀ n ∈ range p, f a n % p ≠ 0)

private theorem rootTest (a : ℕ) : test a = true ↔ clean a := by
  unfold test clean; rw [decide_eq_true_iff]; constructor
  · intro h p hp n d; have pos : 0 < p := (by
    decide +kernel : ∀ q ∈ primes, 0 < q) p hp
    have m := h p hp (n % p) (mem_range.mpr (Nat.mod_lt _ pos)); apply m;
    have eq : (f a (n % p)) % p = (f a n) % p := by simp [f, Nat.add_mod, Nat.pow_mod]
    exact eq.trans (Nat.mod_eq_zero_of_dvd d)
  · intro h p hp n _ eq; exact h p hp n (Nat.dvd_of_mod_eq_zero eq)

private theorem classify (a : ℕ) (hi : a ≤ 1000) (odd : Odd a) :
    clean a ↔ ∃ i : Fin 5, a = good i := by
  rw [← rootTest]
  exact
    (by decide +kernel :
        ∀ a : Fin 1001, Odd a.val → (test a.val = true ↔ ∃ i : Fin 5, a.val = good i))
      ⟨a, by omega⟩ odd

private def primeB (n : ℕ) :=
  decide (2 ≤ n) && ((List.range (n.sqrt + 1)).all (fun d ↦ decide (d < 2 ∨ n % d ≠ 0)))

private theorem primeTest (n : ℕ) : primeB n = true ↔ Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt];
  simp only [primeB, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    List.mem_range];
  apply and_congr_right; intro _; constructor
  · intro h m low hi dv;
    exact (h m (by omega)).elim (by omega) (fun e ↦ e (Nat.mod_eq_zero_of_dvd dv))
  · intro h m hm; by_cases e : m < 2
    · exact Or.inl e
    · exact Or.inr (fun a ↦ h m (by omega) (by omega) (Nat.dvd_of_mod_eq_zero a))

private def truth (i : Fin 5) (j : Fin 400) :=
  primeB (f (good i) j.val)

private def probs : Fin 5 → Array ℕ :=
  ![#[4260167679, 3676501352, 2563152705, 2869326212, 2620082231, 1091103094, 1239417980,
      810554051, 665073185, 924386948, 1948553952, 3372368398, 3292043526],
    #[4294967295, 4278054143, 4117360637, 836755134, 2012703483, 2969291745, 4166798847,
      1686850303, 658450902, 4208951925, 3569004573, 1268280543, 4164515789],
    #[4195614078, 552309903, 131549001, 3086042285, 543773070, 436511392, 2009087971,
      2333883138, 2286340136, 1414283302, 2424758400, 1160511575, 186265888],
    #[2540567485, 1232594542, 64915830, 2480286462, 146512273, 1625334231, 3641253841,
      3968840258, 2458865884, 2255328628, 2569247149, 1121677628, 247749998],
    #[4175296493, 2919115383, 3537008515, 1768774241, 700150988, 429709145, 2326300489,
      2758163497, 3305287119, 866159078, 4169068548, 2628852797, 1649377927]]

private def cached (i : Fin 5) (n : ℕ) : Bool :=
  ((probs i)[n / 32]!).testBit (n % 32)

private theorem ok0 :
    ∀ i : Fin 5, ∀ n : Fin 20, truth i (Fin.ofNat 400 (0 + n.val)) = cached i (0 + n.val) :=
  by decide +kernel

private theorem ok1 :
    ∀ i : Fin 5, ∀ n : Fin 20, truth i (Fin.ofNat 400 (20 + n.val)) = cached i (20 + n.val) :=
  by decide +kernel

private theorem ok2 :
    ∀ i : Fin 5, ∀ n : Fin 20, truth i (Fin.ofNat 400 (40 + n.val)) = cached i (40 + n.val) :=
  by decide +kernel

private theorem ok3 :
    ∀ i : Fin 5, ∀ n : Fin 20, truth i (Fin.ofNat 400 (60 + n.val)) = cached i (60 + n.val) :=
  by decide +kernel

private theorem ok4 :
    ∀ i : Fin 5, ∀ n : Fin 20, truth i (Fin.ofNat 400 (80 + n.val)) = cached i (80 + n.val) :=
  by decide +kernel

private theorem ok5 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (100 + n.val)) = cached i (100 + n.val) :=
  by decide +kernel

private theorem ok6 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (120 + n.val)) = cached i (120 + n.val) :=
  by decide +kernel

private theorem ok7 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (140 + n.val)) = cached i (140 + n.val) :=
  by decide +kernel

private theorem ok8 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (160 + n.val)) = cached i (160 + n.val) :=
  by decide +kernel

private theorem ok9 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (180 + n.val)) = cached i (180 + n.val) :=
  by decide +kernel

private theorem ok10 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (200 + n.val)) = cached i (200 + n.val) :=
  by decide +kernel

private theorem ok11 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (220 + n.val)) = cached i (220 + n.val) :=
  by decide +kernel

private theorem ok12 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (240 + n.val)) = cached i (240 + n.val) :=
  by decide +kernel

private theorem ok13 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (260 + n.val)) = cached i (260 + n.val) :=
  by decide +kernel

private theorem ok14 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (280 + n.val)) = cached i (280 + n.val) :=
  by decide +kernel

private theorem ok15 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (300 + n.val)) = cached i (300 + n.val) :=
  by decide +kernel

private theorem ok16 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (320 + n.val)) = cached i (320 + n.val) :=
  by decide +kernel

private theorem ok17 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (340 + n.val)) = cached i (340 + n.val) :=
  by decide +kernel

private theorem ok18 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (360 + n.val)) = cached i (360 + n.val) :=
  by decide +kernel

private theorem ok19 :
    ∀ i : Fin 5,
      ∀ n : Fin 20, truth i (Fin.ofNat 400 (380 + n.val)) = cached i (380 + n.val) :=
  by decide +kernel

private theorem primeC (i : Fin 5) (n : ℕ) (h : n < 400) :
    (f (good i) n).Prime ↔ cached i n = true := by
  let b : Fin 20 := ⟨n / 20, by omega⟩; let t : Fin 20 := Fin.ofNat 20 n;
  have c :
    ∀ b : Fin 20,
      truth i (Fin.ofNat 400 (20 * b.val + t.val)) = cached i (20 * b.val + t.val) := by
    intro j; fin_cases j
    · exact ok0 i t
    · exact ok1 i t
    · exact ok2 i t
    · exact ok3 i t
    · exact ok4 i t
    · exact ok5 i t
    · exact ok6 i t
    · exact ok7 i t
    · exact ok8 i t
    · exact ok9 i t
    · exact ok10 i t
    · exact ok11 i t
    · exact ok12 i t
    · exact ok13 i t
    · exact ok14 i t
    · exact ok15 i t
    · exact ok16 i t
    · exact ok17 i t
    · exact ok18 i t
    · exact ok19 i t
  have en : 20 * b.val + t.val = n := by change 20 * (n / 20) + n % 20 = n; omega
  have yes := c b; rw [en] at yes; unfold truth at yes;
  change primeB (f (good i) (n % 400)) = _ at yes; rw [Nat.mod_eq_of_lt h] at yes;
  rw [← yes, primeTest]

private theorem val (h : Fin 4) (i : Fin 5) : sizeP (good i) (heights h) = c h i := by
  have top : heights h ≤ 400 := (by
  decide +kernel : ∀ h : Fin 4, heights h ≤ 400) h
  unfold sizeP;
  have eq :
    ((range (heights h)).filter (fun n ↦ (f (good i) n).Prime)) =
      (range (heights h)).filter (fun n ↦ cached i n = true) := by
    ext n; simp only [mem_filter, mem_range]
    exact and_congr_right (fun hn ↦ primeC i n (by omega))
  rw [eq];
  exact
    (by decide +kernel :
        ∀ h : Fin 4,
          ∀ i : Fin 5, ((range (heights h)).filter (fun n ↦ cached i n = true)).card = c h i)
      h i

private theorem firstC (i : Fin 5) :
    ¬(f (good i) (stopAt i)).Prime ∧ ∀ n : ℕ, n < stopAt i → (f (good i) n).Prime := by
  have sm : stopAt i < 400 := (by decide +kernel : ∀ j : Fin 5, stopAt j < 400) i
  have q :
    ∀ i : Fin 5,
      cached i (stopAt i) = false ∧ ∀ n : Fin 400, n.val < stopAt i → cached i n.val = true :=
    by decide +kernel
  constructor
  · rw [primeC i _ sm, (q i).1]; decide
  · intro n hn; exact (primeC _ _ (by omega)).mpr ((q i).2 ⟨n, by omega⟩ hn)

/-- **Five quadratics with identical small-prime obstructions and different prime counts**

For odd $A$ with $1\le A\le1000$, put $f_A(n)=n^2+n+A$. Precisely the values
$A=17,41,437,587,941$ give no roots modulo any of $3,5,7,11,13$. For these five polynomials
in that order the prime counts on $0\le n<H$ are $(31,40,27,28,30)$ at $H=40$,
$(60,86,56,61,63)$ at 100, $(105,156,97,109,115)$ at 200, and $(175,270,168,210,207)$ at 400.
Their first nonprime inputs are $16,40,0,1,1$. The polynomial with $A=41$ wins at all four
heights among these five. The counts for 587 and 941 reverse order between 200 and 400.
No asymptotic prime density is asserted.

Source: Andrew Granville, *On the research contributions of Hugh C. Williams*, in *High Primes
and Misdemeanours: Lectures in Honour of the 60th Birthday of Hugh Cowie Williams*, Fields Inst.
Commun. 41, AMS, 2004, pp. 197–216, [DOI](https://doi.org/10.1090/fic/041/16), section “Prime
Producing Polynomials”, p. 10 of the author's manuscript (not read; unverified). The section and
page locator is not verified against this edition. The five-way classification and finite counts
are derived here. -/
public theorem
  five_quadratics_with_identical_small_prime_obstructions_and_different_prime_counts :
    let primes : Finset ℕ := { 3, 5, 7, 11, 13 }
    let f (a n : ℕ) : ℕ := n ^ 2 + n + a
    let clean (a : ℕ) : Prop := ∀ p ∈ primes, ∀ n : ℕ, ¬p ∣ f a n
    let good : Fin 5 → ℕ := ![17, 41, 437, 587, 941]
    let heights : Fin 4 → ℕ := ![40, 100, 200, 400]
    let sizeP (a h : ℕ) : ℕ := ((range h).filter (fun n ↦ (f a n).Prime)).card
    let c : Fin 4 → Fin 5 → ℕ :=
      ![![31, 40, 27, 28, 30], ![60, 86, 56, 61, 63], ![105, 156, 97, 109, 115],
        ![175, 270, 168, 210, 207]]
    let stopAt : Fin 5 → ℕ := ![16, 40, 0, 1, 1]
    (∀ a : ℕ, a ≤ 1000 → Odd a → (clean a ↔ ∃ i : Fin 5, a = good i)) ∧
      (∀ i : Fin 5, ∀ n : ℕ, Nat.Coprime (f (good i) n) 15015) ∧
        (∀ h : Fin 4, ∀ i : Fin 5, sizeP (good i) (heights h) = c h i) ∧
          (∀ i : Fin 5,
              ¬(f (good i) (stopAt i)).Prime ∧ ∀ n : ℕ, n < stopAt i → (f (good i) n).Prime) ∧
            (∀ h : Fin 4, ∀ i : Fin 5, i ≠ 1 → c h i < c h 1) ∧
              c 2 3 < c 2 4 ∧ c 3 4 < c 3 3 := by
  intro primes f clean good heights sizeP c stopAt
  refine ⟨classify, ?_, val, firstC, by decide +kernel, by decide +kernel, by decide +kernel⟩;
  intro i n
  have cle : MetaMathlibExt.clean (MetaMathlibExt.good i) :=
    (classify _ ((by decide +kernel : ∀ i : Fin 5, MetaMathlibExt.good i ≤ 1000) i)
          ((by decide +kernel : ∀ i : Fin 5, Odd (MetaMathlibExt.good i)) i)).mpr
      ⟨_, rfl⟩
  rw [Nat.coprime_comm];
  change Nat.Coprime (3 * 5 * 7 * 11 * 13) (MetaMathlibExt.f (MetaMathlibExt.good i) n);
  simp only [Nat.coprime_mul_iff_left];
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩ <;>
      apply (Nat.Prime.coprime_iff_not_dvd (by decide)).mpr <;>
    exact cle _ (by decide) n

end MetaMathlibExt
