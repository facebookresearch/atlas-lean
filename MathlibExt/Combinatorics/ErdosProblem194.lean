/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.AP.Basic
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Combinatorics.Compactness
import Mathlib.Data.Finsupp.Lex
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring


/-!
# Erdős Problem 194

The historical proposition `conjecture` asserts that every strict total ordering of the reals
admits monotone arithmetic progressions of every length at least three. The theorem
`conjecture_refuted` disproves it by constructing an ordering with no monotone three-term
progression. Integer residues modulo powers of two give the integer ordering; clearing
finite sets of denominators and Rado's selection lemma give a rational ordering; a rational
basis of the reals extends it lexicographically to the reals.

Source: H. Ardal, T. C. Brown, V. Jungic, Chaotic orderings of the rationals and reals,
Amer. Math. Monthly 118 (2011), no. 10, 921-925 (author PDF),
DOI 10.4169/amer.math.monthly.118.10.921, https://www.sfu.ca/~vjungic/tbrown/tom-3.pdf;
Erdos Problems #194, https://www.erdosproblems.com/194.
-/

@[expose] public section


namespace MathlibExt.Combinatorics.ErdosProblem194Wanted

/-- Every real ordering contains a monotone `k`-term progression
(the historical question, disproved). -/
def conjecture : Prop :=
  ∀ k ≥ 3, ∀ r : ℝ → ℝ → Prop, IsStrictTotalOrder ℝ r →
    ∃ s : List ℝ, s.IsAPOfLength k ∧ (s.Pairwise r ∨ s.Pairwise (flip r))

private def residues (a : ℤ) : Lex (ℕ → ℤ) := toLex fun n ↦ a % 2 ^ n

private theorem residues_injective : Function.Injective residues := by
  intro a b h
  have hab (n : ℕ) : a % 2 ^ n = b % 2 ^ n := congrFun h n
  have hd : (2 : ℤ) ^ (a - b).natAbs ∣ a - b :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (hab _))
  have hlt : (a - b).natAbs < ((2 : ℤ) ^ (a - b).natAbs).natAbs := by
    simpa using Nat.lt_two_pow_self
  exact sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd hlt)

private def integerOrder (a b : ℤ) : Prop := residues a < residues b

private theorem integerOrder_total : IsStrictTotalOrder ℤ integerOrder :=
  residues_injective.isStrictTotalOrder_onFun (r := (· < ·))

private theorem residue_two_choices (a m : ℤ) (hm : 0 < m) :
    a % (2 * m) = a % m ∨ a % (2 * m) = a % m + m := by
  have hnonneg := Int.emod_nonneg a (by omega : 2 * m ≠ 0)
  have hlt := Int.emod_lt_of_pos a (by omega : 0 < 2 * m)
  have hq0 := Int.ediv_nonneg hnonneg (le_of_lt hm)
  have hq2 := Int.ediv_lt_of_lt_mul hm hlt
  have he := Int.mul_ediv_add_emod (a % (2 * m)) m
  rw [Int.emod_emod_of_dvd a (by exact ⟨2, by ring⟩)] at he
  have hq : a % (2 * m) / m = 0 ∨ a % (2 * m) / m = 1 := by omega
  rcases hq with hq | hq <;> rw [hq] at he <;> simp only [mul_zero, zero_add,
    mul_one] at he <;> omega

private theorem integerOrder_chaotic (a b c : ℤ) (he : a + c = 2 * b)
    (hab : integerOrder a b) (hbc : integerOrder b c) : False := by
  obtain ⟨i, hi, hab⟩ := hab
  obtain ⟨j, hj, hbc⟩ := hbc
  change a % 2 ^ i < b % 2 ^ i at hab
  change b % 2 ^ j < c % 2 ^ j at hbc
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have hsame : b % 2 ^ i = c % 2 ^ i := hj i hij
      have hx : (a - b) % 2 ^ i = 0 := by
        have hdiv : 2 ^ i ∣ a - b := by
          have hc : 2 ^ i ∣ c - b := Int.dvd_of_emod_eq_zero
            (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hsame.symm)
          have hd : a - b = -(c - b) := by omega
          rw [hd]
          exact Int.dvd_neg.mpr hc
        exact Int.emod_eq_zero_of_dvd hdiv
      exact False.elim ((ne_of_lt hab) (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hx))
    · exact hij
    · have hsame : a % 2 ^ j = b % 2 ^ j := hi j hij
      have hc : 2 ^ j ∣ a - b := Int.dvd_of_emod_eq_zero
        (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hsame)
      have hd : c - b = -(a - b) := by omega
      have hx : (c - b) % 2 ^ j = 0 := by
        rw [hd]
        exact Int.emod_eq_zero_of_dvd (Int.dvd_neg.mpr hc)
      exact False.elim ((ne_of_lt hbc) (Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr hx).symm)
  subst j
  cases i with
  | zero => norm_num at hab
  | succ n =>
    have hsame₁ : a % 2 ^ n = b % 2 ^ n := hi n (by omega)
    have hsame₂ : b % 2 ^ n = c % 2 ^ n := hj n (by omega)
    have hm : (0 : ℤ) < 2 ^ n := pow_pos (by norm_num) _
    have ha := residue_two_choices a (2 ^ n) hm
    have hb := residue_two_choices b (2 ^ n) hm
    have hc := residue_two_choices c (2 ^ n) hm
    rw [pow_succ] at hab hbc
    rw [mul_comm (2 ^ n) 2] at hab hbc
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;>
      omega

private theorem finite_rational_order (S : Finset ℚ) :
    ∃ r : ℚ → ℚ → Prop,
      (∀ a, ¬ r a a) ∧ (∀ a b c, r a b → r b c → r a c) ∧
      (∀ a ∈ S, ∀ b ∈ S, r a b ∨ a = b ∨ r b a) ∧
      (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a + c = 2 * b → r a b → r b c → False) := by
  classical
  let D : ℕ := ∏ q ∈ S, q.den
  have hD : D ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q _ ↦ q.den_ne_zero)
  let f (q : ℚ) : ℤ := q.num * Int.ofNat (Nat.div D q.den)
  have hf (q : ℚ) (hq : q ∈ S) : (f q : ℚ) = D * q := by
    have hd : q.den ∣ D := Finset.dvd_prod_of_mem _ hq
    calc
      (f q : ℚ) = (q.num : ℚ) * ((D / q.den : ℕ) : ℚ) := by
        change ((q.num * Int.ofNat (Nat.div D q.den) : ℤ) : ℚ) = _
        rw [Int.cast_mul]
        rfl
      _ = ((D / q.den : ℕ) : ℚ) * q.den * q := by rw [mul_assoc, Rat.den_mul_eq_num]; ring
      _ = (((D / q.den) * q.den : ℕ) : ℚ) * q := by push_cast; rfl
      _ = D * q := by rw [Nat.div_mul_cancel hd]
  have hinj {a b : ℚ} (ha : a ∈ S) (hb : b ∈ S) (he : f a = f b) : a = b := by
    have he' := congrArg (fun z : ℤ ↦ (z : ℚ)) he
    rw [hf a ha, hf b hb] at he'
    exact mul_left_cancel₀ (by exact_mod_cast hD) he'
  have := integerOrder_total
  refine ⟨fun a b ↦ integerOrder (f a) (f b), ?_, ?_, ?_, ?_⟩
  · intro a
    exact irrefl (f a)
  · intro a b c hab hbc
    exact _root_.trans hab hbc
  · intro a ha b hb
    rcases trichotomous_of integerOrder (f a) (f b) with hab | he | hba
    · exact Or.inl hab
    · exact Or.inr (Or.inl (hinj ha hb he))
    · exact Or.inr (Or.inr hba)
  · intro a ha b hb c hc he hab hbc
    apply integerOrder_chaotic (f a) (f b) (f c) _ hab hbc
    have he' : (f a : ℚ) + f c = 2 * f b := by
      rw [hf a ha, hf b hb, hf c hc]
      rw [← mul_add, he]
      ring
    exact_mod_cast he'

private theorem rational_chaotic_order :
    ∃ r : ℚ → ℚ → Prop, IsStrictTotalOrder ℚ r ∧
      ∀ a b c, a + c = 2 * b → r a b → r b c → False := by
  classical
  let vertices (t : Finset (ℚ × ℚ)) := t.image Prod.fst ∪ t.image Prod.snd
  let r (S : Finset ℚ) := (finite_rational_order S).choose
  have hr (S : Finset ℚ) := (finite_rational_order S).choose_spec
  let g (t : Finset (ℚ × ℚ)) (p : ℚ × ℚ) : Bool := decide (r (vertices t) p.1 p.2)
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  let R (a b : ℚ) : Prop := χ (a, b) = true
  have hlocal (E : Finset (ℚ × ℚ)) :
      ∃ t, E ⊆ t ∧ ∀ p ∈ E, R p.1 p.2 ↔ r (vertices t) p.1 p.2 := by
    obtain ⟨t, ht, he⟩ := hχ E
    refine ⟨t, ht, fun p hp ↦ ?_⟩
    change χ p = true ↔ _
    rw [he p hp]
    simp [g]
  have hmem (t : Finset (ℚ × ℚ)) (p : ℚ × ℚ) (hp : p ∈ t) :
      p.1 ∈ vertices t ∧ p.2 ∈ vertices t := by
    exact ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ hp)),
      Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ hp))⟩
  refine ⟨R, ?_, ?_⟩
  · refine { irrefl := ?_, trans := ?_, trichotomous := ?_ }
    · intro a b hab hba
      obtain ⟨t, ht, he⟩ := hlocal {(a, b), (b, a)}
      have hm := hmem t (a, b) (ht (by simp))
      rcases (hr (vertices t)).2.2.1 a hm.1 b hm.2 with h | h | h
      · exact False.elim (hab ((he (a, b) (by simp)).mpr h))
      · exact h
      · exact False.elim (hba ((he (b, a) (by simp)).mpr h))
    · intro a ha
      obtain ⟨t, ht, he⟩ := hlocal {(a, a)}
      exact (hr (vertices t)).1 a ((he (a, a) (by simp)).mp ha)
    · intro a b c hab hbc
      obtain ⟨t, ht, he⟩ := hlocal {(a, b), (b, c), (a, c)}
      exact (he (a, c) (by simp)).mpr ((hr (vertices t)).2.1 a b c
        ((he (a, b) (by simp)).mp hab) ((he (b, c) (by simp)).mp hbc))
  · intro a b c hsum hab hbc
    obtain ⟨t, ht, he⟩ := hlocal {(a, b), (b, c)}
    have hm₁ := hmem t (a, b) (ht (by simp))
    have hm₂ := hmem t (b, c) (ht (by simp))
    exact (hr (vertices t)).2.2.2 a hm₁.1 b hm₁.2 c hm₂.2 hsum
      ((he (a, b) (by simp)).mp hab) ((he (b, c) (by simp)).mp hbc)

private theorem real_chaotic_order :
    ∃ r : ℝ → ℝ → Prop, IsStrictTotalOrder ℝ r ∧
      ∀ a b c, a + c = 2 * b → r a b → r b c → False := by
  classical
  obtain ⟨q, hq, hchaos⟩ := rational_chaotic_order
  have := hq
  let B := Module.Basis.ofVectorSpace ℚ ℝ
  let o := @Finsupp.Lex.linearOrder (Module.Basis.ofVectorSpaceIndex ℚ ℝ) ℚ
    inferInstance inferInstance (linearOrderOfSTO q)
  have H : IsStrictTotalOrder (Module.Basis.ofVectorSpaceIndex ℚ ℝ →₀ ℚ)
      (Finsupp.Lex (· < ·) q) := @instIsStrictTotalOrderLt _ o
  refine ⟨fun a b ↦ Finsupp.Lex (· < ·) q (B.repr a) (B.repr b),
    B.repr.injective.isStrictTotalOrder_onFun (r := Finsupp.Lex (· < ·) q), ?_⟩
  intro a b c hsum hab hbc
  obtain ⟨i, hi, hab⟩ := hab
  obtain ⟨j, hj, hbc⟩ := hbc
  have hs (k : Module.Basis.ofVectorSpaceIndex ℚ ℝ) :
      B.repr a k + B.repr c k = B.repr b k + B.repr b k := by
    have he := congrArg (fun x : ℝ ↦ B.repr x k) hsum
    simpa only [two_mul, map_add, Finsupp.add_apply] using he
  have hij : i = j := by
    rcases lt_trichotomy i j with hij | hij | hij
    · have he : B.repr a i = B.repr b i := by
        apply add_right_cancel (b := B.repr b i)
        have hsame : B.repr c i = B.repr b i := (hj i hij).symm
        simpa only [hsame] using hs i
      exact False.elim (irrefl_of q _ (he ▸ hab))
    · exact hij
    · have he : B.repr b j = B.repr c j := by
        apply add_left_cancel (a := B.repr b j)
        have hsame : B.repr a j = B.repr b j := hi j hij
        simpa only [hsame] using (hs j).symm
      exact False.elim (irrefl_of q _ (he.symm ▸ hbc))
  subst j
  exact hchaos (B.repr a i) (B.repr b i) (B.repr c i) (by simpa only [two_mul] using hs i)
    hab hbc

/--
Resolved false: Ardal-Brown-Jungic prove that some linear ordering of R has no monotone 3-term
AP. They call such orderings chaotic: a+c=2b never has b strictly between a and c. The Lean
target says every strict total order on R contains, for every k>=3, a k-term AP list that is
r-chain-ordered or reverse-ordered. Their order at k=3 refutes it. A constant list (d=0) can
never be Pairwise for a strict order, so no degenerate witness exists. This records external
mathematics; no external Lean proof was replayed or imported by this migration. Source: H.
Ardal, T. C. Brown, V. Jungic, Chaotic orderings of the rationals and reals, Amer. Math. Monthly
118 (2011), no. 10, 921-925 (author PDF), DOI 10.4169/amer.math.monthly.118.10.921,
https://www.sfu.ca/~vjungic/tbrown/tom-3.pdf; Erdos Problems #194,
https://www.erdosproblems.com/194. Moved from `OpenConjectures/Combinatorics/ErdosProblem194`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨r, hr, hchaos⟩ := real_chaotic_order
  have hnot (x y z : ℝ) (hsum : x + z = 2 * y) :
      ¬ ([x, y, z].Pairwise r ∨ [x, y, z].Pairwise (flip r)) := by
    rintro (hp | hp)
    · exact hchaos x y z hsum (List.rel_of_pairwise_cons hp (by simp))
        (List.rel_of_pairwise_cons hp.of_cons (by simp))
    · exact hchaos z y x (by simpa only [add_comm] using hsum)
        (List.rel_of_pairwise_cons hp.of_cons (by simp))
        (List.rel_of_pairwise_cons hp (by simp))
  obtain ⟨s, ⟨a, d, hs⟩, hp⟩ := h 3 (by omega) r hr
  have hs' : s = [a, a + d, a + 2 * d] ∨ s = [a + 2 * d, a + d, a] := by
    simpa [List.IsAPOfLengthWith, List.range_succ, two_nsmul] using hs
  rcases hs' with rfl | rfl
  · exact hnot a (a + d) (a + 2 * d) (by ring) hp
  · exact hnot (a + 2 * d) (a + d) a (by ring) hp

end MathlibExt.Combinatorics.ErdosProblem194Wanted
