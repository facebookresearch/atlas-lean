/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import MathlibExt.GameTheory.SocialChoice.QuantitativeArrow.Bridge
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import MathlibExt.Analysis.Fourier.BooleanCubeInfluence

/-!
# Quantitative Arrow stability

Copied from the Formal-Math repository's formalization of Elchanan Mossel's paper
*A Quantitative Arrow Theorem* (arXiv:0903.2574v4),
`FormalizedPapers/Probability/Mossel2009/QuantitativeArrow/Stability.lean`.
-/

namespace MathlibExt.GameTheory.SocialChoice.QuantitativeArrow

open scoped BigOperators Finset

private lemma ranking_comparison_mass {k : ℕ} (μ : Ranking k → ℝ)
    (hsum : (∑ r : Ranking k, μ r) = 1)
    (hsym : ∀ r, μ (reverseRanking r) = μ r)
    (p : AlternativePair k) (b : Bool) :
    (∑ r : Ranking k, if rankingOutcome r p = b then μ r else 0) = 1 / 2 := by
  classical
  let e : Equiv.Perm (Ranking k) := reverseRanking_involutive.toPerm reverseRanking
  have he (r : Ranking k) : e r = reverseRanking r := rfl
  have hf : (∑ r : Ranking k, if rankingOutcome r p = b then μ r else 0) =
      ∑ r : Ranking k, if rankingOutcome r p = !b then μ r else 0 := by
    calc
      _ = ∑ r : Ranking k, if rankingOutcome (e r) p = b then μ (e r) else 0 :=
        (Equiv.sum_comp e _).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro r _
        rw [he, rankingOutcome_reverseRanking, hsym]
        cases b <;> cases rankingOutcome r p <;> rfl
  have ht : (∑ r : Ranking k, if rankingOutcome r p = b then μ r else 0) +
      (∑ r : Ranking k, if rankingOutcome r p = !b then μ r else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hsum]
    apply Finset.sum_congr rfl
    intro r _
    cases b <;> cases rankingOutcome r p <;> simp
  linarith

private lemma profile_comparison_mass {k n : ℕ} (μ : Ranking k → ℝ)
    (hsum : (∑ r : Ranking k, μ r) = 1)
    (hsym : ∀ r, μ (reverseRanking r) = μ r)
    (p : AlternativePair k) (b : Fin n → Bool) :
    profileProbability μ (fun x => ∀ i, rankingOutcome (x i) p = b i) = (1 / 2 : ℝ) ^ n := by
  classical
  unfold profileProbability
  calc
    _ = ∑ x : Profile k n, ∏ i : Fin n,
        if rankingOutcome (x i) p = b i then μ (x i) else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : ∀ i, rankingOutcome (x i) p = b i
      · simp [hx]
      · rw [ite_eq_right hx]
        obtain ⟨i, hi⟩ := not_forall.mp hx
        symm
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp [hi]
    _ = ∏ i : Fin n, ∑ r : Ranking k,
        if rankingOutcome r p = b i then μ r else 0 :=
      (Fintype.prod_sum (fun (i : Fin n) (r : Ranking k) =>
        if rankingOutcome r p = b i then μ r else 0)).symm
    _ = _ := by simp [ranking_comparison_mass μ hsum hsym]

private lemma ranking_comparison_surjective {k n : ℕ} (p : AlternativePair k)
    (b : Fin n → Bool) :
    ∃ x : Profile k n, ∀ i, rankingOutcome (x i) p = b i := by
  let r : Ranking k := Equiv.refl (Fin k)
  have hr : rankingOutcome r p = true := by
    simp [rankingOutcome, r, p.property]
  refine ⟨fun i => if b i then r else reverseRanking r, ?_⟩
  intro i
  cases h : b i <;> simp [h, rankingOutcome_reverseRanking, hr]

private abbrev BooleanCube (n : ℕ) := _root_.BooleanCube.BoolCube n

private noncomputable def cubeAverage {n : ℕ} (f : BooleanCube n → ℝ) : ℝ :=
  (∑ x : BooleanCube n, f x) / (2 : ℝ) ^ n

private abbrev boolSign (b : Bool) : ℝ := _root_.BooleanCube.cubeVal b

private abbrev walshCharacter {n : ℕ} (S : Finset (Fin n))
    (x : BooleanCube n) : ℝ := _root_.BooleanCube.cubeChi n S x

private noncomputable abbrev walshCoefficient {n : ℕ} (f : BooleanCube n → ℝ)
    (S : Finset (Fin n)) : ℝ := _root_.BooleanCube.boolFourierCoeff n f S

private lemma walshCoefficient_as_average {n : ℕ} (f : BooleanCube n → ℝ) (S : Finset (Fin n)) :
    walshCoefficient f S = cubeAverage (fun x => f x * walshCharacter S x) := by
  exact _root_.BooleanCube.boolFourierCoeff_eq_sum_div_two_pow f S

private lemma boolSign_sq (b : Bool) : boolSign b ^ 2 = 1 := by
  simpa only [pow_two] using _root_.BooleanCube.cubeVal_mul_self b

private lemma cubeAverage_const {n : ℕ} (c : ℝ) :
    cubeAverage (n := n) (fun _ => c) = c := by
  classical
  simp [cubeAverage, BooleanCube, Fintype.card_fin,
    Fintype.card_bool]

private lemma cubeAverage_add {n : ℕ} (f g : BooleanCube n → ℝ) :
    cubeAverage (fun x => f x + g x) = cubeAverage f + cubeAverage g := by
  simp [cubeAverage, Finset.sum_add_distrib, add_div]

private lemma cubeAverage_sub {n : ℕ} (f g : BooleanCube n → ℝ) :
    cubeAverage (fun x => f x - g x) = cubeAverage f - cubeAverage g := by
  simp [cubeAverage, Finset.sum_sub_distrib, sub_div]

private lemma cubeAverage_mul_const {n : ℕ} (f : BooleanCube n → ℝ) (c : ℝ) :
    cubeAverage (fun x => f x * c) = cubeAverage f * c := by
  simp [cubeAverage, Finset.sum_mul, div_mul_eq_mul_div]

private lemma cubeAverage_nonneg {n : ℕ} (f : BooleanCube n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    0 ≤ cubeAverage f := by
  exact div_nonneg (Finset.sum_nonneg (fun x _ => hf x)) (pow_nonneg (by norm_num) _)

private lemma cubeAverage_mono {n : ℕ} (f g : BooleanCube n → ℝ) (hf : ∀ x, f x ≤ g x) :
    cubeAverage f ≤ cubeAverage g := by
  exact div_le_div_of_nonneg_right (Finset.sum_le_sum (fun x _ => hf x))
    (pow_nonneg (by norm_num) _)

private lemma cubeAverage_equiv {n : ℕ} (e : BooleanCube n ≃ BooleanCube n)
    (f : BooleanCube n → ℝ) : cubeAverage (fun x => f (e x)) = cubeAverage f := by
  unfold cubeAverage
  rw [e.sum_comp]

private lemma profile_pair_expectation {k n : ℕ} (μ : Ranking k → ℝ)
    (hsum : (∑ r : Ranking k, μ r) = 1)
    (hsym : ∀ r, μ (reverseRanking r) = μ r)
    (p : AlternativePair k) (f : BooleanCube n → ℝ) :
    (∑ x : Profile k n, (∏ i : Fin n, μ (x i)) *
      f (fun i => rankingOutcome (x i) p)) = cubeAverage f := by
  classical
  calc
    _ = ∑ x : Profile k n, ∑ b : BooleanCube n,
        if (fun i => rankingOutcome (x i) p) = b then (∏ i : Fin n, μ (x i)) * f b
        else 0 := by simp
    _ = ∑ b : BooleanCube n, profileProbability μ
        (fun x => ∀ i, rankingOutcome (x i) p = b i) * f b := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro b _
      unfold profileProbability
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : (fun i => rankingOutcome (x i) p) = b
      · simp [funext_iff.mp h]
      · have h' : ¬ ∀ i, rankingOutcome (x i) p = b i := fun ht => h (funext ht)
        simp [h, h']
    _ = cubeAverage f := by
      rw [cubeAverage]
      simp only [profile_comparison_mass μ hsum hsym, one_div, inv_pow]
      rw [← Finset.mul_sum, div_eq_mul_inv, mul_comm]

private abbrev flipCube {n : ℕ} (i : Fin n) (x : BooleanCube n) : BooleanCube n :=
  _root_.BooleanCube.flipCoord x i

private lemma flipCube_involutive {n : ℕ} (i : Fin n) : Function.Involutive (flipCube i) := by
  exact _root_.BooleanCube.flipCoord_involutive i

private lemma walshCharacter_average {n : ℕ} (S : Finset (Fin n)) :
    cubeAverage (walshCharacter S) = if S = ∅ then 1 else 0 := by
  unfold cubeAverage
  rw [_root_.BooleanCube.sum_cubeChi_eq_ite]
  split_ifs <;> simp

private def ValidTriple (a b c : Bool) : Prop := ¬ (a = b ∧ b = c)

private def TripleRuleTransitive {n : ℕ}
    (f g h : BooleanCube n → Bool) : Prop :=
  ∀ x y z, (∀ i, ValidTriple (x i) (y i) (z i)) → ValidTriple (f x) (g y) (h z)

private def Pivotal {n : ℕ} (f : BooleanCube n → Bool) (i : Fin n) : Prop :=
  ∃ x, f (Function.update x i false) ≠ f (Function.update x i true)

private lemma bool_eq_not_iff {a b : Bool} : a = !b ↔ a ≠ b := by
  cases a <;> cases b <;> simp

private lemma validTriple_not_left (a b : Bool) : ValidTriple a b (!a) := by
  intro h
  have hn : a ≠ !a := by cases a <;> simp
  exact hn (h.1.trans h.2)

private lemma validTriple_not_middle (a b : Bool) : ValidTriple a b (!b) := by
  intro h
  have hn : b ≠ !b := by cases b <;> simp
  exact hn h.2

private lemma validTriple_rotate {a b c : Bool} : ValidTriple a b c ↔ ValidTriple b c a := by
  unfold ValidTriple
  constructor
  · intro h hc
    exact h ⟨(hc.1.trans hc.2).symm, hc.1⟩
  · intro h hc
    exact h ⟨hc.2, (hc.1.trans hc.2).symm⟩

private lemma validTriple_swap {a b c : Bool} : ValidTriple a b c ↔ ValidTriple b a c := by
  unfold ValidTriple
  constructor
  · intro h hc
    exact h ⟨hc.1.symm, hc.1.trans hc.2⟩
  · intro h hc
    exact h ⟨hc.1.symm, hc.1.trans hc.2⟩

private lemma TripleRuleTransitive.rotate {n : ℕ} {f g h : BooleanCube n → Bool}
    (ht : TripleRuleTransitive f g h) : TripleRuleTransitive g h f := by
  intro x y z hv
  apply validTriple_rotate.mp
  apply ht z x y
  intro i
  exact validTriple_rotate.mpr (hv i)

private lemma TripleRuleTransitive.swap {n : ℕ} {f g h : BooleanCube n → Bool}
    (ht : TripleRuleTransitive f g h) : TripleRuleTransitive g f h := by
  intro x y z hv
  apply validTriple_swap.mp
  apply ht y x z
  intro i
  exact validTriple_swap.mpr (hv i)

private lemma bool_surjective_of_ne (f : Bool → Bool) (hf : f false ≠ f true) :
    Function.Surjective f := by
  intro b
  cases h0 : f false <;> cases h1 : f true
  · exact False.elim (hf (h0.trans h1.symm))
  · cases b
    · exact ⟨false, h0⟩
    · exact ⟨true, h1⟩
  · cases b
    · exact ⟨true, h1⟩
    · exact ⟨false, h0⟩
  · exact False.elim (hf (h0.trans h1.symm))

private lemma distinct_pivots_produce_cycle {n : ℕ} {f g h : BooleanCube n → Bool}
    {i j : Fin n} (hij : i ≠ j) (hf : Pivotal f i) (hg : Pivotal g j) :
    ∃ x y z, (∀ l, ValidTriple (x l) (y l) (z l)) ∧ f x = g y ∧ g y = h z := by
  classical
  obtain ⟨x, hx⟩ := hf
  obtain ⟨y, hy⟩ := hg
  let z : BooleanCube n := Function.update (fun l => !x l) i (!y i)
  obtain ⟨a, ha⟩ := bool_surjective_of_ne (fun a => f (Function.update x i a)) hx (h z)
  obtain ⟨b, hb⟩ := bool_surjective_of_ne (fun b => g (Function.update y j b)) hy (h z)
  refine ⟨Function.update x i a, Function.update y j b, z, ?_, ha.trans hb.symm, hb⟩
  intro l
  by_cases hl : l = i
  · subst l
    simpa [z, Function.update_of_ne hij] using validTriple_not_middle a (y i)
  · simpa [z, Function.update_of_ne hl] using
      validTriple_not_left (x l) (Function.update y j b l)

private lemma TripleRuleTransitive.pivots_equal {n : ℕ} {f g h : BooleanCube n → Bool}
    (ht : TripleRuleTransitive f g h) {i j : Fin n}
    (hf : Pivotal f i) (hg : Pivotal g j) : i = j := by
  by_contra hij
  obtain ⟨x, y, z, hv, hfg, hgh⟩ := distinct_pivots_produce_cycle hij hf hg
  exact ht x y z hv ⟨hfg, hgh⟩

private lemma nonpivotal_update {n : ℕ} {f : BooleanCube n → Bool} {i : Fin n}
    (hi : ¬ Pivotal f i) (x : BooleanCube n) (b : Bool) :
    f (Function.update x i b) = f x := by
  have he : f (Function.update x i false) = f (Function.update x i true) := by
    by_contra hn
    exact hi ⟨x, hn⟩
  have hself : f (Function.update x i (x i)) = f x := by
    rw [Function.update_eq_self]
  cases hb : b <;> cases hx : x i
  · simpa [hx] using hself
  · rw [hx] at hself
    exact he.trans hself
  · rw [hx] at hself
    exact he.symm.trans hself
  · simpa [hx] using hself

private lemma depends_on_pivotal_coordinates {n : ℕ} (f : BooleanCube n → Bool)
    (x y : BooleanCube n) (hxy : ∀ i, Pivotal f i → x i = y i) : f x = f y := by
  classical
  have h : ∀ s : Finset (Fin n), ∀ x y : BooleanCube n,
      (∀ i, i ∉ s → x i = y i) →
      (∀ i, Pivotal f i → x i = y i) → f x = f y := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro x y h _
      exact congrArg f (funext (fun i => h i (Finset.notMem_empty i)))
    | @insert i s his ih =>
      intro x y h hp
      by_cases hpi : Pivotal f i
      · apply ih x y
        · intro j hj
          by_cases hji : j = i
          · subst j
            exact hp i hpi
          · exact h j (by simp [hj, hji])
        · exact hp
      · calc
          f x = f (Function.update x i (y i)) := (nonpivotal_update hpi x (y i)).symm
          _ = f y := by
            apply ih
            · intro j hj
              by_cases hji : j = i
              · subst j
                simp
              · rw [Function.update_of_ne hji]
                exact h j (by simp [hj, hji])
            · intro j hj
              have hji : j ≠ i := fun he => hpi (he ▸ hj)
              rw [Function.update_of_ne hji]
              exact hp j hj
  apply h Finset.univ x y
  · intro i hi
    exact False.elim (hi (Finset.mem_univ i))
  · exact hxy

private lemma no_pivots_iff_constant {n : ℕ} (f : BooleanCube n → Bool) :
    (∀ i, ¬ Pivotal f i) ↔ ∃ b, ∀ x, f x = b := by
  constructor
  · intro hf
    refine ⟨f (fun _ => false), fun x => depends_on_pivotal_coordinates f x _ ?_⟩
    intro i hi
    exact False.elim (hf i hi)
  · rintro ⟨b, hb⟩ i ⟨x, hx⟩
    exact hx ((hb _).trans (hb _).symm)

private lemma pivot_exists_of_nonconstant {n : ℕ} (f : BooleanCube n → Bool)
    (hf : ¬ ∃ b, ∀ x, f x = b) : ∃ i, Pivotal f i := by
  classical
  by_contra hn
  apply hf
  exact (no_pivots_iff_constant f).mp (not_exists.mp hn)

private lemma factors_through_single_pivot {n : ℕ} (f : BooleanCube n → Bool) (i : Fin n)
    (hf : ∀ j, Pivotal f j → j = i) :
    ∃ u : Bool → Bool, ∀ x, f x = u (x i) := by
  refine ⟨fun b => f (fun _ => b), ?_⟩
  intro x
  apply depends_on_pivotal_coordinates
  intro j hj
  rw [hf j hj]

private lemma nonconstant_bool_rule_surjective {n : ℕ} (f : BooleanCube n → Bool)
    (hf : ¬ ∃ b, ∀ x, f x = b) : Function.Surjective f := by
  intro b
  by_contra h
  apply hf
  refine ⟨!b, ?_⟩
  intro x
  exact bool_eq_not_iff.mpr (fun hx => h ⟨x, hx⟩)

private lemma TripleRuleTransitive.third_nonconstant {n : ℕ} {f g h : BooleanCube n → Bool}
    (ht : TripleRuleTransitive f g h)
    (hf : ¬ ∃ b, ∀ x, f x = b) (hg : ¬ ∃ b, ∀ x, g x = b) :
    ¬ ∃ b, ∀ x, h x = b := by
  rintro ⟨b, hb⟩
  obtain ⟨x, hx⟩ := nonconstant_bool_rule_surjective f hf b
  obtain ⟨y, hy⟩ := nonconstant_bool_rule_surjective g hg b
  let z : BooleanCube n := fun i => !x i
  exact ht x y z (fun i => validTriple_not_left (x i) (y i))
    ⟨hx.trans hy.symm, hy.trans (hb z).symm⟩

private lemma unary_transitive_surjective_equal (f g h : Bool → Bool)
    (hf : Function.Surjective f) (hg : Function.Surjective g) (hh : Function.Surjective h)
    (ht : ∀ a b c, ValidTriple a b c → ValidTriple (f a) (g b) (h c)) :
    f = g ∧ g = h := by
  have hp : ∀ a b c, f a = g b → g b = h c → a = b ∧ b = c := by
    intro a b c hab hbc
    by_contra hn
    exact ht a b c hn ⟨hab, hbc⟩
  have hfg : f = g := by
    funext a
    obtain ⟨b, hb⟩ := hg (f a)
    obtain ⟨c, hc⟩ := hh (f a)
    obtain ⟨hab, _⟩ := hp a b c hb.symm (hb.trans hc.symm)
    simpa [hab] using hb.symm
  refine ⟨hfg, ?_⟩
  funext b
  obtain ⟨a, ha⟩ := hf (g b)
  obtain ⟨c, hc⟩ := hh (g b)
  obtain ⟨_, hbc⟩ := hp a b c ha hc.symm
  simpa [hbc] using hc.symm

private lemma surjective_bool_is_id_or_not (f : Bool → Bool) (hf : Function.Surjective f) :
    (∀ b, f b = b) ∨ (∀ b, f b = !b) := by
  have hi : f false ≠ f true := by
    intro h
    obtain ⟨b, hb⟩ := hf (!(f false))
    have he : f b = f false := by cases b <;> simp [h]
    have hn : f false ≠ !(f false) := by cases f false <;> simp
    exact hn (he.symm.trans hb)
  cases h0 : f false <;> cases h1 : f true
  · exact False.elim (hi (h0.trans h1.symm))
  · exact Or.inl (fun b => by cases b <;> assumption)
  · exact Or.inr (fun b => by cases b <;> assumption)
  · exact False.elim (hi (h0.trans h1.symm))

private lemma transitive_two_nonconstant_are_dictatorial {n : ℕ}
    (f g h : BooleanCube n → Bool) (ht : TripleRuleTransitive f g h)
    (hf : ¬ ∃ b, ∀ x, f x = b) (hg : ¬ ∃ b, ∀ x, g x = b) :
    ∃ i : Fin n,
      (∀ x, f x = x i ∧ g x = x i ∧ h x = x i) ∨
      (∀ x, f x = !x i ∧ g x = !x i ∧ h x = !x i) := by
  have hh := ht.third_nonconstant hf hg
  obtain ⟨i, hi⟩ := pivot_exists_of_nonconstant f hf
  obtain ⟨j, hj⟩ := pivot_exists_of_nonconstant g hg
  have hji : j = i := (ht.pivots_equal hi hj).symm
  subst j
  have hfp : ∀ j, Pivotal f j → j = i := fun j hj' => ht.pivots_equal hj' hj
  have hgp : ∀ j, Pivotal g j → j = i := fun j hj' => (ht.pivots_equal hi hj').symm
  have hhp : ∀ j, Pivotal h j → j = i := fun j hj' => ht.rotate.rotate.pivots_equal hj' hi
  obtain ⟨u, hu⟩ := factors_through_single_pivot f i hfp
  obtain ⟨v, hv⟩ := factors_through_single_pivot g i hgp
  obtain ⟨w, hw⟩ := factors_through_single_pivot h i hhp
  have hu' : Function.Surjective u := by
    intro b
    obtain ⟨x, hx⟩ := nonconstant_bool_rule_surjective f hf b
    exact ⟨x i, (hu x).symm.trans hx⟩
  have hv' : Function.Surjective v := by
    intro b
    obtain ⟨x, hx⟩ := nonconstant_bool_rule_surjective g hg b
    exact ⟨x i, (hv x).symm.trans hx⟩
  have hw' : Function.Surjective w := by
    intro b
    obtain ⟨x, hx⟩ := nonconstant_bool_rule_surjective h hh b
    exact ⟨x i, (hw x).symm.trans hx⟩
  have ht' : ∀ a b c, ValidTriple a b c → ValidTriple (u a) (v b) (w c) := by
    intro a b c habc
    have hr := ht (fun _ => a) (fun _ => b) (fun _ => c) (fun _ => habc)
    rwa [hu, hv, hw] at hr
  obtain ⟨huv, hvw⟩ := unary_transitive_surjective_equal u v w hu' hv' hw' ht'
  have hfv : ∀ x, f x = u (x i) := hu
  have hgv : ∀ x, g x = u (x i) := by simpa [huv] using hv
  have hhv : ∀ x, h x = u (x i) := by simpa [huv, hvw] using hw
  refine ⟨i, ?_⟩
  rcases surjective_bool_is_id_or_not u hu' with hu0 | hu1
  · exact Or.inl (fun x => by simp [hfv, hgv, hhv, hu0])
  · exact Or.inr (fun x => by simp [hfv, hgv, hhv, hu1])

private def TripleDegenerate {n : ℕ} (f g h : BooleanCube n → Bool) : Prop :=
  (∃ b, (∀ x, f x = b) ∧ (∀ x, g x = !b)) ∨
  (∃ b, (∀ x, g x = b) ∧ (∀ x, h x = !b)) ∨
  (∃ b, (∀ x, h x = b) ∧ (∀ x, f x = !b))

private lemma TripleDegenerate.rotate {n : ℕ} {f g h : BooleanCube n → Bool}
    (hd : TripleDegenerate f g h) : TripleDegenerate g h f := by
  rcases hd with hfg | hgh | hhf
  · exact Or.inr (Or.inr hfg)
  · exact Or.inl hgh
  · exact Or.inr (Or.inl hhf)

private lemma transitive_two_constant_degenerate {n : ℕ}
    (f g h : BooleanCube n → Bool) (ht : TripleRuleTransitive f g h)
    (hf : ∃ b, ∀ x, f x = b) (hg : ∃ b, ∀ x, g x = b) :
    TripleDegenerate f g h := by
  obtain ⟨a, ha⟩ := hf
  obtain ⟨b, hb⟩ := hg
  by_cases hab : a = b
  · subst b
    refine Or.inr (Or.inl ⟨a, hb, ?_⟩)
    intro z
    apply bool_eq_not_iff.mpr
    intro hz
    let x : BooleanCube n := fun i => !z i
    have hvalid : ∀ i, ValidTriple (x i) (z i) (z i) := by
      intro i he
      have hn : (!z i) ≠ z i := by cases z i <;> simp
      exact hn he.1
    exact ht x z z hvalid ⟨(ha x).trans (hb z).symm, (hb z).trans hz.symm⟩
  · refine Or.inl ⟨a, ha, ?_⟩
    intro x
    exact (hb x).trans (bool_eq_not_iff.mpr (Ne.symm hab))

private lemma exact_three_rule_classification {n : ℕ}
    (f g h : BooleanCube n → Bool) (ht : TripleRuleTransitive f g h) :
    TripleDegenerate f g h ∨
      ∃ i : Fin n,
        (∀ x, f x = x i ∧ g x = x i ∧ h x = x i) ∨
        (∀ x, f x = !x i ∧ g x = !x i ∧ h x = !x i) := by
  classical
  by_cases hf : ∃ b, ∀ x, f x = b
  · by_cases hg : ∃ b, ∀ x, g x = b
    · exact Or.inl (transitive_two_constant_degenerate f g h ht hf hg)
    · by_cases hh : ∃ b, ∀ x, h x = b
      · exact Or.inl ((transitive_two_constant_degenerate h f g ht.rotate.rotate hh hf).rotate)
      · exact False.elim (ht.rotate.third_nonconstant hg hh hf)
  · by_cases hg : ∃ b, ∀ x, g x = b
    · by_cases hh : ∃ b, ∀ x, h x = b
      · exact Or.inl ((transitive_two_constant_degenerate g h f ht.rotate hg hh).rotate.rotate)
      · exact False.elim (ht.rotate.rotate.third_nonconstant hh hf hg)
    · exact Or.inr (transitive_two_nonconstant_are_dictatorial f g h ht hf hg)

private lemma cubeAverage_succ {n : ℕ} (f : BooleanCube (n + 1) → ℝ) :
    cubeAverage f =
      (cubeAverage (fun x => f (Fin.cons false x)) +
        cubeAverage (fun x => f (Fin.cons true x))) / 2 := by
  unfold cubeAverage
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)) f,
    Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, pow_succ]
  change ((∑ y, f (Fin.cons true y)) + (∑ y, f (Fin.cons false y))) /
      (2 ^ n * 2) = _
  ring

private lemma walshCharacter_mul_average {n : ℕ} (S T : Finset (Fin n)) :
    cubeAverage (fun x => walshCharacter S x * walshCharacter T x) =
      if S = T then 1 else 0 := by
  classical
  unfold cubeAverage
  change (∑ x, _root_.BooleanCube.cubeChi n S x * _root_.BooleanCube.cubeChi n T x) /
    (2 : ℝ) ^ n = _
  rw [_root_.BooleanCube.sum_cubeChi_mul_cubeChi_eq_ite]
  split_ifs <;> simp

private lemma walsh_reconstruction {n : ℕ} (f : BooleanCube n → ℝ) (x : BooleanCube n) :
    f x = ∑ S : Finset (Fin n), walshCoefficient f S * walshCharacter S x := by
  exact (_root_.BooleanCube.sum_boolFourierCoeff_mul_cubeChi f x).symm

private lemma reverse_two_point_power (m : ℕ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    ((a + b) / 2) ^ (2 * 2 ^ m) ≤
      ((a ^ (2 ^ m) + b ^ (2 ^ m)) / 2) ^ 2 -
        (1 - 1 / (2 : ℝ) ^ m) * ((a ^ (2 ^ m) - b ^ (2 ^ m)) / 2) ^ 2 := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    let A := a ^ (2 ^ m)
    let B := b ^ (2 ^ m)
    let c : ℝ := 1 - 1 / (2 : ℝ) ^ (m + 1)
    have hp : (0 : ℝ) < 2 ^ m := pow_pos (by norm_num) _
    have hple : (1 : ℝ) ≤ 2 ^ m := one_le_pow₀ (by norm_num)
    have hc0 : 0 ≤ c := by
      dsimp [c]
      have h := one_le_pow₀ (n := m + 1) (show (1 : ℝ) ≤ 2 by norm_num)
      have hh : 1 / (2 : ℝ) ^ (m + 1) ≤ 1 := (div_le_one (pow_pos (by norm_num) _)).mpr h
      linarith
    have hc1 : c ≤ 1 := by
      dsimp [c]
      have hh : 0 ≤ 1 / (2 : ℝ) ^ (m + 1) := by positivity
      linarith
    have he : ((A + B) / 2) ^ 2 - (1 - 1 / (2 : ℝ) ^ m) * ((A - B) / 2) ^ 2 =
        (1 - c) * ((A ^ 2 + B ^ 2) / 2) + c * (A * B) := by
      dsimp [c]
      rw [pow_succ]
      ring
    change ((a + b) / 2) ^ (2 * 2 ^ m) ≤
      ((A + B) / 2) ^ 2 - (1 - 1 / (2 : ℝ) ^ m) * ((A - B) / 2) ^ 2 at ih
    rw [he] at ih
    have hn : 0 ≤ ((a + b) / 2) ^ (2 * 2 ^ m) := by positivity
    have hi2 := mul_self_le_mul_self hn ih
    have hvar : 0 ≤ c * (1 - c) * (((A ^ 2 + B ^ 2) / 2) - A * B) ^ 2 :=
      mul_nonneg (mul_nonneg hc0 (sub_nonneg.mpr hc1)) (sq_nonneg _)
    have hsquare : ((1 - c) * ((A ^ 2 + B ^ 2) / 2) + c * (A * B)) ^ 2 ≤
        ((A ^ 2 + B ^ 2) / 2) ^ 2 - c * ((A ^ 2 - B ^ 2) / 2) ^ 2 := by
      nlinarith only [hvar]
    rw [← pow_two, ← pow_two] at hi2
    have hr := le_trans hi2 hsquare
    rw [pow_two, ← pow_add] at hr
    have hex : 2 * 2 ^ m + 2 * 2 ^ m = 2 * 2 ^ (m + 1) := by
      rw [pow_succ]
      omega
    rw [hex] at hr
    have heA : A ^ 2 = a ^ (2 ^ (m + 1)) := by
      dsimp [A]
      rw [← pow_mul, pow_succ]
    have heB : B ^ 2 = b ^ (2 ^ (m + 1)) := by
      dsimp [B]
      rw [← pow_mul, pow_succ]
    simpa only [heA, heB, c] using hr

private lemma nonnegative_bilinear_from_squares (a b c d ρ u v : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (_hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hb : |b| ≤ a) (hd : |d| ≤ c) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (h1 : u ^ 2 ≤ a ^ 2 - ρ * b ^ 2)
    (h2 : v ^ 2 ≤ c ^ 2 - ρ * d ^ 2) : u * v ≤ a * c + ρ * b * d := by
  have hprod : |b * d| ≤ a * c := by
    rw [abs_mul]
    exact mul_le_mul hb hd (abs_nonneg _) ha
  have hscale : ρ * |b * d| ≤ a * c :=
    (mul_le_mul_of_nonneg_left hprod hρ0).trans
      (by nlinarith [mul_nonneg ha hc])
  have hepos : 0 ≤ a * c + ρ * b * d := by
    have hl := neg_abs_le (b * d)
    nlinarith
  have hmul := mul_le_mul h1 h2 (sq_nonneg _) (le_trans (sq_nonneg _) h1)
  have hex : 0 ≤ ρ * (a * d + b * c) ^ 2 := mul_nonneg hρ0 (sq_nonneg _)
  have hs : (u * v) ^ 2 ≤ (a * c + ρ * b * d) ^ 2 := by
    nlinarith only [hmul, hex]
  nlinarith [mul_nonneg _hu _hv]

private lemma reverse_two_point_asymmetric (m l : ℕ) (a b c d : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (ρ : ℝ) (hρ : |ρ| ≤
      Real.sqrt (1 - 1 / (2 : ℝ) ^ m) * Real.sqrt (1 - 1 / (2 : ℝ) ^ l)) :
    ((a + b) / 2) ^ (2 ^ m) * ((c + d) / 2) ^ (2 ^ l) ≤
      (1 + ρ) / 4 * (a ^ (2 ^ m) * c ^ (2 ^ l) + b ^ (2 ^ m) * d ^ (2 ^ l)) +
      (1 - ρ) / 4 * (a ^ (2 ^ m) * d ^ (2 ^ l) + b ^ (2 ^ m) * c ^ (2 ^ l)) := by
  let A := (a ^ (2 ^ m) + b ^ (2 ^ m)) / 2
  let B := (a ^ (2 ^ m) - b ^ (2 ^ m)) / 2
  let C := (c ^ (2 ^ l) + d ^ (2 ^ l)) / 2
  let D := (c ^ (2 ^ l) - d ^ (2 ^ l)) / 2
  let u := ((a + b) / 2) ^ (2 ^ m)
  let v := ((c + d) / 2) ^ (2 ^ l)
  let r := Real.sqrt (1 - 1 / (2 : ℝ) ^ m)
  let s := Real.sqrt (1 - 1 / (2 : ℝ) ^ l)
  have hM : 0 ≤ 1 - 1 / (2 : ℝ) ^ m := by
    have hh : 1 / (2 : ℝ) ^ m ≤ 1 :=
      (div_le_one (pow_pos (by norm_num) _)).mpr (one_le_pow₀ (by norm_num))
    linarith
  have hL : 0 ≤ 1 - 1 / (2 : ℝ) ^ l := by
    have hh : 1 / (2 : ℝ) ^ l ≤ 1 :=
      (div_le_one (pow_pos (by norm_num) _)).mpr (one_le_pow₀ (by norm_num))
    linarith
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hrsq : r ^ 2 = 1 - 1 / (2 : ℝ) ^ m := Real.sq_sqrt hM
  have hssq : s ^ 2 = 1 - 1 / (2 : ℝ) ^ l := Real.sq_sqrt hL
  have hr1 : r ≤ 1 := by
    have hh : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    nlinarith
  have hs1 : s ≤ 1 := by
    have hh : 0 ≤ 1 / (2 : ℝ) ^ l := by positivity
    nlinarith
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hu : 0 ≤ u := by dsimp [u]; positivity
  have hv : 0 ≤ v := by dsimp [v]; positivity
  have hB : |B| ≤ A := by
    apply abs_le.mpr
    dsimp [A, B]
    constructor <;> nlinarith [pow_nonneg ha (2 ^ m), pow_nonneg hb (2 ^ m)]
  have hD : |D| ≤ C := by
    apply abs_le.mpr
    dsimp [C, D]
    constructor <;> nlinarith [pow_nonneg hc (2 ^ l), pow_nonneg hd (2 ^ l)]
  have hB' : |r * (|B|)| ≤ A := by
    rw [abs_of_nonneg (mul_nonneg hr0 (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hB hr0).trans (by nlinarith)
  have hD' : |-(s * (|D|))| ≤ C := by
    rw [abs_neg, abs_of_nonneg (mul_nonneg hs0 (abs_nonneg _))]
    exact (mul_le_mul_of_nonneg_left hD hs0).trans (by nlinarith)
  have h1 : u ^ 2 ≤ A ^ 2 - 1 * (r * |B|) ^ 2 := by
    have hh := reverse_two_point_power m a b ha hb
    change ((a + b) / 2) ^ (2 * 2 ^ m) ≤ A ^ 2 - (1 - 1 / (2 : ℝ) ^ m) * B ^ 2 at hh
    dsimp [u]
    rw [← pow_mul, Nat.mul_comm (2 ^ m) 2, one_mul, mul_pow, sq_abs, hrsq]
    exact hh
  have h2 : v ^ 2 ≤ C ^ 2 - 1 * (-(s * |D|)) ^ 2 := by
    have hh := reverse_two_point_power l c d hc hd
    change ((c + d) / 2) ^ (2 * 2 ^ l) ≤ C ^ 2 - (1 - 1 / (2 : ℝ) ^ l) * D ^ 2 at hh
    dsimp [v]
    rw [← pow_mul, Nat.mul_comm (2 ^ l) 2, one_mul, neg_sq, mul_pow, sq_abs, hssq]
    exact hh
  have hh := nonnegative_bilinear_from_squares A (r * |B|) C (-(s * |D|))
    1 u v hA hC hu hv hB' hD' (by norm_num) (by norm_num) h1 h2
  have hbound : -(r * s * |B| * |D|) ≤ ρ * B * D := by
    have hn := neg_abs_le (ρ * B * D)
    rw [abs_mul, abs_mul] at hn
    have hp := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hρ (abs_nonneg B)) (abs_nonneg D)
    change |ρ| * |B| * |D| ≤ r * s * |B| * |D| at hp
    linarith
  change u * v ≤ _
  calc
    _ ≤ A * C + ρ * B * D := by nlinarith only [hh, hbound]
    _ = _ := by dsimp [A, B, C, D]; ring

private noncomputable def bitJointWeight (ρ : ℝ) (a b : Bool) : ℝ :=
  (1 + ρ * boolSign a * boolSign b) / 4

private noncomputable def cubeJointWeight {n : ℕ} (ρ : ℝ) (x y : BooleanCube n) : ℝ :=
  ∏ i : Fin n, bitJointWeight ρ (x i) (y i)

private noncomputable def jointAverage {n : ℕ} (ρ : ℝ) (f g : BooleanCube n → ℝ) : ℝ :=
  ∑ x : BooleanCube n, ∑ y : BooleanCube n, cubeJointWeight ρ x y * f x * g y

private lemma bitJointWeight_nonneg (ρ : ℝ) (hρ : |ρ| ≤ 1) (a b : Bool) :
    0 ≤ bitJointWeight ρ a b := by
  have hs := abs_le.mp hρ
  cases a <;> cases b <;> dsimp [bitJointWeight, boolSign] <;> linarith

private lemma cubeJointWeight_nonneg {n : ℕ} (ρ : ℝ) (hρ : |ρ| ≤ 1) (x y : BooleanCube n) :
    0 ≤ cubeJointWeight ρ x y := by
  exact Finset.prod_nonneg (fun i _ => bitJointWeight_nonneg ρ hρ _ _)

private lemma cubeJointWeight_succ {n : ℕ} (ρ : ℝ) (a b : Bool) (x y : BooleanCube n) :
    cubeJointWeight ρ (Fin.cons a x) (Fin.cons b y) =
      bitJointWeight ρ a b * cubeJointWeight ρ x y := by
  simp [cubeJointWeight, Fin.prod_univ_succ]

private lemma jointAverage_succ {n : ℕ} (ρ : ℝ) (f g : BooleanCube (n + 1) → ℝ) :
    jointAverage ρ f g =
      ∑ x : BooleanCube n, ∑ y : BooleanCube n, cubeJointWeight ρ x y *
        ((1 + ρ) / 4 * (f (Fin.cons false x) * g (Fin.cons false y) +
          f (Fin.cons true x) * g (Fin.cons true y)) +
        (1 - ρ) / 4 * (f (Fin.cons false x) * g (Fin.cons true y) +
          f (Fin.cons true x) * g (Fin.cons false y))) := by
  unfold jointAverage
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))]
  rw [Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro y _
  simp only [Fintype.sum_bool]
  change (cubeJointWeight ρ (Fin.cons true x) (Fin.cons true y) * f (Fin.cons true x) *
      g (Fin.cons true y) + cubeJointWeight ρ (Fin.cons false x) (Fin.cons true y) *
        f (Fin.cons false x) * g (Fin.cons true y)) +
    (cubeJointWeight ρ (Fin.cons true x) (Fin.cons false y) * f (Fin.cons true x) *
      g (Fin.cons false y) + cubeJointWeight ρ (Fin.cons false x) (Fin.cons false y) *
        f (Fin.cons false x) * g (Fin.cons false y)) = _
  simp only [cubeJointWeight_succ]
  norm_num [bitJointWeight, boolSign]
  ring

private lemma cube_reverse_correlation (m l n : ℕ) (ρ : ℝ)
    (hρ : |ρ| ≤ Real.sqrt (1 - 1 / (2 : ℝ) ^ m) * Real.sqrt (1 - 1 / (2 : ℝ) ^ l))
    (hρ1 : |ρ| ≤ 1) (f g : BooleanCube n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) :
    cubeAverage f ^ (2 ^ m) * cubeAverage g ^ (2 ^ l) ≤
      jointAverage ρ (fun x => f x ^ (2 ^ m)) (fun y => g y ^ (2 ^ l)) := by
  induction n with
  | zero =>
    simp [cubeAverage, jointAverage, cubeJointWeight, BooleanCube]
  | succ n ih =>
    let u : BooleanCube n → ℝ := fun x => (f (Fin.cons false x) + f (Fin.cons true x)) / 2
    let v : BooleanCube n → ℝ := fun y => (g (Fin.cons false y) + g (Fin.cons true y)) / 2
    have hu : ∀ x, 0 ≤ u x := fun x => div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)
    have hv : ∀ y, 0 ≤ v y := fun y => div_nonneg (add_nonneg (hg _) (hg _)) (by norm_num)
    have heu : cubeAverage f = cubeAverage u := by
      rw [cubeAverage_succ]
      dsimp only [u]
      simp only [div_eq_mul_inv]
      change _ = cubeAverage (fun x =>
        (f (Fin.cons false x) + f (Fin.cons true x)) * (2 : ℝ)⁻¹)
      rw [cubeAverage_mul_const, cubeAverage_add]
    have hev : cubeAverage g = cubeAverage v := by
      rw [cubeAverage_succ]
      dsimp only [v]
      simp only [div_eq_mul_inv]
      change _ = cubeAverage (fun x =>
        (g (Fin.cons false x) + g (Fin.cons true x)) * (2 : ℝ)⁻¹)
      rw [cubeAverage_mul_const, cubeAverage_add]
    rw [heu, hev, jointAverage_succ]
    apply (ih u v hu hv).trans
    unfold jointAverage
    apply Finset.sum_le_sum
    intro x _
    apply Finset.sum_le_sum
    intro y _
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (cubeJointWeight_nonneg ρ hρ1 x y)
    exact reverse_two_point_asymmetric m l _ _ _ _ (hf _) (hf _) (hg _) (hg _) ρ hρ

private lemma walsh_parseval_sq {n : ℕ} (f : BooleanCube n → ℝ) :
    cubeAverage (fun x => f x ^ 2) = ∑ S : Finset (Fin n), walshCoefficient f S ^ 2 := by
  simpa only [cubeAverage, walshCoefficient, _root_.BooleanCube.expect_eq_sum_div_two_pow] using
    _root_.BooleanCube.expect_sq_eq_sum_boolFourierCoeff_sq f

private lemma cubeAverage_mul_mul_le {n : ℕ} (f g : BooleanCube n → ℝ) :
    cubeAverage (fun x => f x * g x) ^ 2 ≤
      cubeAverage (fun x => f x ^ 2) * cubeAverage (fun x => g x ^ 2) := by
  unfold cubeAverage
  rw [div_pow, div_mul_div_comm]
  simpa only [pow_two] using div_le_div_of_nonneg_right
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g)
      (sq_nonneg ((2 : ℝ) ^ n))

private lemma cubeAverage_div_const {n : ℕ} (f : BooleanCube n → ℝ) (c : ℝ) :
    cubeAverage (fun x => f x / c) = cubeAverage f / c := by
  simp only [div_eq_mul_inv, cubeAverage_mul_const]

private lemma cubeAverage_const_mul {n : ℕ} (c : ℝ) (f : BooleanCube n → ℝ) :
    cubeAverage (fun x => c * f x) = c * cubeAverage f := by
  simp only [mul_comm c, cubeAverage_mul_const]

private noncomputable abbrev cubeNoise {n : ℕ} (t : ℝ) (f : BooleanCube n → ℝ)
    (x : BooleanCube n) : ℝ := _root_.BooleanCube.boolNoiseOp t f x

private lemma cubeNoise_spectral {n : ℕ} (t : ℝ) (f : BooleanCube n → ℝ) (x : BooleanCube n) :
    cubeNoise t f x = ∑ S : Finset (Fin n), t ^ S.card * walshCoefficient f S * walshCharacter S x := by
  exact _root_.BooleanCube.boolNoiseOp_eq_sum t f x

private lemma cubeNoise_kernel {n : ℕ} (t : ℝ) (f : BooleanCube n → ℝ) (x : BooleanCube n) :
    cubeNoise t f x = cubeAverage (fun y =>
      (∏ i : Fin n, (1 + t * boolSign (x i) * boolSign (y i))) * f y) := by
  unfold cubeNoise _root_.BooleanCube.boolNoiseOp cubeAverage
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  rw [Finset.prod_div_distrib]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  ring

private lemma cubeNoise_const {n : ℕ} (t c : ℝ) (x : BooleanCube n) :
    cubeNoise t (fun _ => c) x = c := by
  exact congrFun (_root_.BooleanCube.boolNoiseOp_const t c) x

private lemma cubeNoise_nonneg {n : ℕ} (t : ℝ) (ht : |t| ≤ 1)
    (f : BooleanCube n → ℝ) (hf : ∀ x, 0 ≤ f x) (x : BooleanCube n) :
    0 ≤ cubeNoise t f x := by
  exact _root_.BooleanCube.boolNoiseOp_nonneg ht hf x

private lemma cubeNoise_mono {n : ℕ} (t : ℝ) (ht : |t| ≤ 1)
    (f g : BooleanCube n → ℝ) (hfg : ∀ x, f x ≤ g x) (x : BooleanCube n) :
    cubeNoise t f x ≤ cubeNoise t g x := by
  rw [cubeNoise_kernel, cubeNoise_kernel]
  apply cubeAverage_mono
  intro y
  apply mul_le_mul_of_nonneg_left (hfg y)
  apply Finset.prod_nonneg
  intro i _
  have hs := abs_le.mp ht
  cases hx : x i <;> cases hy : y i <;> dsimp [boolSign] <;> linarith

private lemma cubeNoise_mem_unit_interval {n : ℕ} (t : ℝ) (ht : |t| ≤ 1)
    (f : BooleanCube n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (x : BooleanCube n) :
    0 ≤ cubeNoise t f x ∧ cubeNoise t f x ≤ 1 := by
  refine ⟨cubeNoise_nonneg t ht f (fun y => (hf y).1) x, ?_⟩
  simpa [cubeNoise_const] using cubeNoise_mono t ht f (fun _ => 1) (fun y => (hf y).2) x

private lemma walshCoefficient_cubeNoise {n : ℕ} (t : ℝ) (f : BooleanCube n → ℝ)
    (S : Finset (Fin n)) :
    walshCoefficient (cubeNoise t f) S = t ^ S.card * walshCoefficient f S := by
  exact _root_.BooleanCube.boolFourierCoeff_boolNoiseOp t f S

private noncomputable def cubeDifference {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n)
    (x : BooleanCube n) : ℝ :=
  (f x - f (flipCube i x)) / 2

private noncomputable abbrev cubeInfluence {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n) : ℝ :=
  _root_.BooleanCube.boolInfluence f i

private lemma cubeInfluence_as_average {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n) :
    cubeInfluence f i = cubeAverage (fun x => cubeDifference f i x ^ 2) := by
  exact _root_.BooleanCube.expect_eq_sum_div_two_pow _

private lemma cubeInfluence_fourier {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n) :
    cubeInfluence f i = ∑ S : Finset (Fin n), if i ∈ S then walshCoefficient f S ^ 2 else 0 := by
  simpa only [Finset.sum_filter] using _root_.BooleanCube.boolInfluence_eq_sum_sq f i

private lemma joint_fourier_formula {n : ℕ} (ρ : ℝ) (f g : BooleanCube n → ℝ) :
    jointAverage ρ f g =
      ∑ S : Finset (Fin n), ρ ^ S.card * walshCoefficient f S * walshCoefficient g S := by
  have h : jointAverage ρ f g = cubeAverage (fun x => f x * cubeNoise ρ g x) := by
    unfold jointAverage cubeAverage cubeNoise _root_.BooleanCube.boolNoiseOp
    simp only [Finset.sum_div, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    rw [cubeJointWeight, Finset.prod_div_distrib]
    simp only [bitJointWeight, Finset.prod_div_distrib, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    have h₄ : (4 : ℝ) ^ n = 2 ^ n * 2 ^ n := by rw [← mul_pow]; norm_num
    rw [h₄]
    ring
  rw [h, show cubeAverage (fun x => f x * cubeNoise ρ g x) =
    𝔼 x, f x * cubeNoise ρ g x from
      (_root_.BooleanCube.expect_eq_sum_div_two_pow _).symm]
  rw [_root_.BooleanCube.expect_mul_eq_sum_boolFourierCoeff_mul]
  apply Finset.sum_congr rfl
  intro S _
  rw [_root_.BooleanCube.boolFourierCoeff_boolNoiseOp]
  ring

private lemma jointAverage_noise_error {n : ℕ} (ρ t : ℝ) (f g : BooleanCube n → ℝ) :
    |jointAverage ρ f g - jointAverage ρ (cubeNoise t f) (cubeNoise t g)| ≤
      ∑ S : Finset (Fin n), |ρ ^ S.card * (1 - (t ^ S.card) ^ 2)| *
        |walshCoefficient f S * walshCoefficient g S| := by
  classical
  simp only [joint_fourier_formula, walshCoefficient_cubeNoise]
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ S : Finset (Fin n), |ρ ^ S.card * walshCoefficient f S * walshCoefficient g S -
        ρ ^ S.card * (t ^ S.card * walshCoefficient f S) * (t ^ S.card * walshCoefficient g S)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro S _
      rw [← abs_mul]
      congr 1
      ring

private noncomputable def multilinearEval {n : ℕ} (c : Finset (Fin n) → ℝ) (z : Fin n → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), c S * ∏ i ∈ S, z i

private noncomputable def coefficientEnergy {n : ℕ} (c : Finset (Fin n) → ℝ) : ℝ :=
  ∑ S : Finset (Fin n), c S ^ 2

private noncomputable def coefficientInfluence {n : ℕ} (c : Finset (Fin n) → ℝ) (i : Fin n) : ℝ :=
  ∑ S : Finset (Fin n), if i ∈ S then c S ^ 2 else 0

private lemma multilinearEval_update {n : ℕ} (c : Finset (Fin n) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) (a : ℝ) :
    multilinearEval c (Function.update x i a) =
      (∑ S : Finset (Fin n), if i ∈ S then 0 else c S * ∏ j ∈ S, x j) +
      a * (∑ S : Finset (Fin n), if i ∈ S then c S * ∏ j ∈ S.erase i, x j else 0) := by
  classical
  unfold multilinearEval
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro S _
  by_cases hi : i ∈ S
  · simp only [hi, ite_true, zero_add]
    rw [← Finset.mul_prod_erase _ _ hi]
    simp only [Function.update_self]
    have he : (∏ j ∈ S.erase i, Function.update x i a j) = ∏ j ∈ S.erase i, x j := by
      apply Finset.prod_congr rfl
      intro j hj
      exact Function.update_of_ne (Finset.mem_erase.mp hj).1 a x
    rw [he]
    ring
  · simp only [hi, ite_false, mul_zero, add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro j hj
    have hji : j ≠ i := fun h => hi (h ▸ hj)
    exact Function.update_of_ne hji a x

private lemma taylor_quadratic_remainder (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ)
    (B : ℝ) (hB : ∀ x, |iteratedDeriv 3 ψ x| ≤ B) (x y : ℝ) :
    |ψ y - (ψ x + deriv ψ x * (y - x) + iteratedDeriv 2 ψ x * (y - x) ^ 2 / 2)| ≤
      B * |y - x| ^ 3 / 6 := by
  by_cases hxy : x = y
  · subst y
    simp
  · have hcd : ContDiffOn ℝ (2 + 1) ψ (Set.uIcc x y) := hψ.contDiffOn
    obtain ⟨z, hz, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hxy hcd
    have hd1 : iteratedDerivWithin 1 ψ (Set.uIcc x y) x = deriv ψ x := by
      rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
        (hψ.of_le (by norm_num)).contDiffAt (Set.left_mem_uIcc)]
      simp only [iteratedDeriv_one]
    have hd2 : iteratedDerivWithin 2 ψ (Set.uIcc x y) x = iteratedDeriv 2 ψ x :=
      iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hxy)
        (hψ.of_le (by norm_num)).contDiffAt Set.left_mem_uIcc
    have hp : taylorWithinEval ψ 2 (Set.uIcc x y) x y =
        ψ x + deriv ψ x * (y - x) + iteratedDeriv 2 ψ x * (y - x) ^ 2 / 2 := by
      rw [taylorWithinEval_succ ψ 1, taylorWithinEval_succ ψ 0, taylor_within_zero_eval]
      norm_num only [Nat.factorial, Nat.cast_one, hd1, hd2, smul_eq_mul]
      ring
    rw [← hp, he, abs_div, abs_mul, abs_pow]
    norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, abs_of_nonneg]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (hB z) (by positivity))
      (by norm_num)

private lemma discrete_replacement_bound {A C : Type*} [Fintype A] [Fintype C]
    (μ : A → ℝ) (ν : C → ℝ) (X : A → ℝ) (Y : C → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (hν : ∀ c, 0 ≤ ν c)
    (hsumμ : (∑ a, μ a) = 1) (hsumν : (∑ c, ν c) = 1)
    (hmean : (∑ a, μ a * X a) = ∑ c, ν c * Y c)
    (hsecond : (∑ a, μ a * X a ^ 2) = ∑ c, ν c * Y c ^ 2)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (B : ℝ)
    (hB : ∀ z, |iteratedDeriv 3 ψ z| ≤ B) (s t : ℝ) :
    |(∑ a, μ a * ψ (s + t * X a)) - (∑ c, ν c * ψ (s + t * Y c))| ≤
      B * |t| ^ 3 / 6 * ((∑ a, μ a * |X a| ^ 3) + (∑ c, ν c * |Y c| ^ 3)) := by
  classical
  let p : ℝ → ℝ := fun z => ψ s + deriv ψ s * (t * z) + iteratedDeriv 2 ψ s * (t * z) ^ 2 / 2
  have hp : (∑ a, μ a * p (X a)) = ∑ c, ν c * p (Y c) := by
    dsimp [p]
    simp only [mul_add, Finset.sum_add_distrib]
    have he (a b c d : ℝ) : a * (b * (c * d)) = b * c * (a * d) := by ring
    have he2 (a b c d : ℝ) : a * (b * (c * d) ^ 2 / 2) =
        b * c ^ 2 / 2 * (a * d ^ 2) := by ring
    simp only [← Finset.sum_mul, hsumμ, hsumν, he, he2, ← Finset.mul_sum, hmean, hsecond]
  have hx (z : ℝ) : |ψ (s + t * z) - p z| ≤ B * |t| ^ 3 / 6 * |z| ^ 3 := by
    have hh := taylor_quadratic_remainder ψ hψ B hB s (s + t * z)
    simp only [add_sub_cancel_left] at hh
    change |ψ (s + t * z) - p z| ≤ _ at hh
    rw [abs_mul, mul_pow] at hh
    convert hh using 1
    ring
  have hμerror : |∑ a, μ a * (ψ (s + t * X a) - p (X a))| ≤
      B * |t| ^ 3 / 6 * (∑ a, μ a * |X a| ^ 3) := by
    calc
      _ ≤ ∑ a, |μ a * (ψ (s + t * X a) - p (X a))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro a _
        rw [abs_mul, abs_of_nonneg (hμ a)]
        have hh := mul_le_mul_of_nonneg_left (hx (X a)) (hμ a)
        convert hh using 1
        ring
  have hνerror : |∑ c, ν c * (ψ (s + t * Y c) - p (Y c))| ≤
      B * |t| ^ 3 / 6 * (∑ c, ν c * |Y c| ^ 3) := by
    calc
      _ ≤ ∑ c, |ν c * (ψ (s + t * Y c) - p (Y c))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ _ := by
        rw [Finset.mul_sum]
        apply Finset.sum_le_sum
        intro c _
        rw [abs_mul, abs_of_nonneg (hν c)]
        have hh := mul_le_mul_of_nonneg_left (hx (Y c)) (hν c)
        convert hh using 1
        ring
  have he : (∑ a, μ a * ψ (s + t * X a)) - (∑ c, ν c * ψ (s + t * Y c)) =
      (∑ a, μ a * (ψ (s + t * X a) - p (X a))) -
        (∑ c, ν c * (ψ (s + t * Y c) - p (Y c))) := by
    simp only [mul_sub, Finset.sum_sub_distrib, hp]
    ring
  rw [he]
  exact (abs_sub _ _).trans (by nlinarith only [hμerror, hνerror])

private abbrev TripleVote := Bool × Bool × Bool

private def reverseTripleVote (v : TripleVote) : TripleVote := (!v.1, !v.2.1, !v.2.2)

private abbrev legalTripleVote (v : TripleVote) : Prop := ¬ (v.1 = v.2.1 ∧ v.2.1 = v.2.2)

private noncomputable def tripleExpectation (μ : TripleVote → ℝ) (f : TripleVote → ℝ) : ℝ :=
  ∑ v : TripleVote, μ v * f v

private lemma tripleExpectation_expand (μ : TripleVote → ℝ) (f : TripleVote → ℝ) :
    tripleExpectation μ f =
      μ (true, true, true) * f (true, true, true) +
      μ (true, true, false) * f (true, true, false) +
      (μ (true, false, true) * f (true, false, true) +
      μ (true, false, false) * f (true, false, false)) +
      (μ (false, true, true) * f (false, true, true) +
      μ (false, true, false) * f (false, true, false) +
      (μ (false, false, true) * f (false, false, true) +
      μ (false, false, false) * f (false, false, false))) := by
  simp only [tripleExpectation, Fintype.sum_prod_type, Fintype.sum_bool]

private lemma triple_first_moments (μ : TripleVote → ℝ)
    (hsym : ∀ v, μ (reverseTripleVote v) = μ v) :
    tripleExpectation μ (fun v => boolSign v.1) = 0 ∧
    tripleExpectation μ (fun v => boolSign v.2.1) = 0 ∧
    tripleExpectation μ (fun v => boolSign v.2.2) = 0 := by
  have h1 := hsym (true, true, true)
  have h2 := hsym (true, true, false)
  have h3 := hsym (true, false, true)
  have h4 := hsym (false, true, true)
  simp only [reverseTripleVote, Bool.not_true, Bool.not_false] at h1 h2 h3 h4
  norm_num only [tripleExpectation_expand, boolSign, _root_.BooleanCube.cubeVal,
    mul_one, mul_neg_one]
  constructor
  · linarith
  constructor <;> linarith

private lemma triple_pair_correlation_bounds (μ : TripleVote → ℝ) (α : ℝ)
    (hsum : (∑ v : TripleVote, μ v) = 1)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v) :
    |tripleExpectation μ (fun v => boolSign v.1 * boolSign v.2.1)| ≤ 1 - 4 * α ∧
    |tripleExpectation μ (fun v => boolSign v.2.1 * boolSign v.2.2)| ≤ 1 - 4 * α ∧
    |tripleExpectation μ (fun v => boolSign v.2.2 * boolSign v.1)| ≤ 1 - 4 * α := by
  have ha := hmin (true, true, false) (by simp [legalTripleVote])
  have hb := hmin (true, false, true) (by simp [legalTripleVote])
  have hc := hmin (false, true, true) (by simp [legalTripleVote])
  have hd := hmin (false, false, true) (by simp [legalTripleVote])
  have he := hmin (false, true, false) (by simp [legalTripleVote])
  have hf := hmin (true, false, false) (by simp [legalTripleVote])
  have haa := hμ (true, true, true)
  have hbb := hμ (false, false, false)
  have hcc := hμ (true, true, false)
  have hdd := hμ (true, false, true)
  have hee := hμ (false, true, true)
  have hff := hμ (false, false, true)
  have hgg := hμ (false, true, false)
  have hhh := hμ (true, false, false)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
  norm_num only [tripleExpectation_expand, boolSign, _root_.BooleanCube.cubeVal,
    mul_one, one_mul, mul_neg_one, neg_mul, mul_neg, neg_neg, abs_le]
  constructor
  · constructor <;> linarith
  constructor <;> constructor <;> linarith

private lemma triple_minimum_le (μ : TripleVote → ℝ) (α : ℝ)
    (hsum : (∑ v : TripleVote, μ v) = 1)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v) : α ≤ 1 / 6 := by
  have ha := hmin (true, true, false) (by simp [legalTripleVote])
  have hb := hmin (true, false, true) (by simp [legalTripleVote])
  have hc := hmin (false, true, true) (by simp [legalTripleVote])
  have hd := hmin (false, false, true) (by simp [legalTripleVote])
  have he := hmin (false, true, false) (by simp [legalTripleVote])
  have hf := hmin (true, false, false) (by simp [legalTripleVote])
  have haa := hμ (true, true, true)
  have hbb := hμ (false, false, false)
  simp only [Fintype.sum_prod_type, Fintype.sum_bool] at hsum
  linarith

private noncomputable def starBitWeight (r : ℝ) (v : TripleVote) : ℝ :=
  (1 + r * (boolSign v.1 * boolSign v.2.1 +
    boolSign v.2.1 * boolSign v.2.2 + boolSign v.2.2 * boolSign v.1)) / 8

private lemma starBitWeight_nonneg (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (v : TripleVote) :
    0 ≤ starBitWeight r v := by
  rcases v with ⟨a, b, c⟩
  cases a <;> cases b <;> cases c <;> norm_num [starBitWeight, boolSign] <;> linarith

private lemma three_square_product (A B C D E F u v w r : ℝ)
    (hA : 0 ≤ A) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hB : |B| ≤ A) (hD : |D| ≤ C) (hF : |F| ≤ E)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hu : u ^ 2 ≤ A ^ 2 - r * B ^ 2)
    (hv : v ^ 2 ≤ C ^ 2 - r * D ^ 2)
    (hw : w ^ 2 ≤ E ^ 2 - r * F ^ 2) :
    u * v * w ≤ A * C * E + r * (B * D * E + A * D * F + B * C * F) := by
  have hB0 := abs_le.mp hB
  have hD0 := abs_le.mp hD
  have hF0 := abs_le.mp hF
  have hpos : 0 ≤ A * C * E + r * (B * D * E + A * D * F + B * C * F) := by
    have he : A * C * E + r * (B * D * E + A * D * F + B * C * F) =
        (1 - r) * A * C * E + r / 2 *
          ((A + B) * (C + D) * (E + F) + (A - B) * (C - D) * (E - F)) := by ring
    rw [he]
    apply add_nonneg
    · exact mul_nonneg (mul_nonneg (mul_nonneg (sub_nonneg.mpr hr1) hA) hC) hE
    · apply mul_nonneg (div_nonneg hr0 (by norm_num))
      apply add_nonneg
      · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
      · exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)
  have hR : 0 ≤ A ^ 2 - r * B ^ 2 := (sq_nonneg u).trans hu
  have hS : 0 ≤ C ^ 2 - r * D ^ 2 := (sq_nonneg v).trans hv
  have hT : 0 ≤ E ^ 2 - r * F ^ 2 := (sq_nonneg w).trans hw
  have hp := mul_le_mul (mul_le_mul hu hv (sq_nonneg _) hR) hw (sq_nonneg _)
    (mul_nonneg hR hS)
  have he : (A * C * E + r * (B * D * E + A * D * F + B * C * F)) ^ 2 =
      (A ^ 2 - r * B ^ 2) * (C ^ 2 - r * D ^ 2) * (E ^ 2 - r * F ^ 2) +
        r * (B * C * E + A * D * E + A * C * F + r * B * D * F) ^ 2 := by ring
  have hnon := mul_nonneg hr0 (sq_nonneg (B * C * E + A * D * E + A * C * F + r * B * D * F))
  have hh : (u * v * w) ^ 2 ≤ (A * C * E + r * (B * D * E + A * D * F + B * C * F)) ^ 2 := by
    rw [he, mul_pow, mul_pow]
    exact hp.trans (le_add_of_nonneg_right hnon)
  nlinarith

private lemma star_reverse_one (m : ℕ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 - 1 / (2 : ℝ) ^ m) (f g h : Bool → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hh : ∀ a, 0 ≤ h a) :
    ((f false + f true) / 2) ^ (2 ^ m) * ((g false + g true) / 2) ^ (2 ^ m) *
        ((h false + h true) / 2) ^ (2 ^ m) ≤
      ∑ v : TripleVote, starBitWeight r v * f v.1 ^ (2 ^ m) *
        g v.2.1 ^ (2 ^ m) * h v.2.2 ^ (2 ^ m) := by
  have hr1 : r ≤ 1 := by
    have hp : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    linarith
  have hs (f : Bool → ℝ) (hf : ∀ a, 0 ≤ f a) :
      (((f false + f true) / 2) ^ (2 ^ m)) ^ 2 ≤
        ((f false ^ (2 ^ m) + f true ^ (2 ^ m)) / 2) ^ 2 -
          r * ((f false ^ (2 ^ m) - f true ^ (2 ^ m)) / 2) ^ 2 := by
    have h := reverse_two_point_power m (f false) (f true) (hf false) (hf true)
    rw [← pow_mul, Nat.mul_comm (2 ^ m) 2]
    exact h.trans (by nlinarith [sq_nonneg ((f false ^ (2 ^ m) - f true ^ (2 ^ m)) / 2)])
  have hsum (f : Bool → ℝ) (hf : ∀ a, 0 ≤ f a) :
      0 ≤ (f false ^ (2 ^ m) + f true ^ (2 ^ m)) / 2 :=
    div_nonneg (add_nonneg (pow_nonneg (hf _) _) (pow_nonneg (hf _) _)) (by norm_num)
  have hdiff (f : Bool → ℝ) (hf : ∀ a, 0 ≤ f a) :
      |(f false ^ (2 ^ m) - f true ^ (2 ^ m)) / 2| ≤
        (f false ^ (2 ^ m) + f true ^ (2 ^ m)) / 2 := by
    apply abs_le.mpr
    constructor <;> nlinarith [pow_nonneg (hf false) (2 ^ m), pow_nonneg (hf true) (2 ^ m)]
  have hb := three_square_product
    ((f false ^ (2 ^ m) + f true ^ (2 ^ m)) / 2)
    ((f false ^ (2 ^ m) - f true ^ (2 ^ m)) / 2)
    ((g false ^ (2 ^ m) + g true ^ (2 ^ m)) / 2)
    ((g false ^ (2 ^ m) - g true ^ (2 ^ m)) / 2)
    ((h false ^ (2 ^ m) + h true ^ (2 ^ m)) / 2)
    ((h false ^ (2 ^ m) - h true ^ (2 ^ m)) / 2)
    (((f false + f true) / 2) ^ (2 ^ m)) (((g false + g true) / 2) ^ (2 ^ m))
    (((h false + h true) / 2) ^ (2 ^ m)) r
    (hsum f hf) (hsum g hg) (hsum h hh) (hdiff f hf) (hdiff g hg) (hdiff h hh)
    hr0 hr1 (hs f hf) (hs g hg) (hs h hh)
  convert hb using 1
  simp [starBitWeight, Fintype.sum_prod_type, boolSign]
  ring

private noncomputable def tripleProductExpectation {n : ℕ} (μ : TripleVote → ℝ)
    (f : (Fin n → TripleVote) → ℝ) : ℝ :=
  ∑ x : Fin n → TripleVote, (∏ i : Fin n, μ (x i)) * f x

private lemma tripleProductExpectation_mono {n : ℕ} (μ : TripleVote → ℝ) (hμ : ∀ v, 0 ≤ μ v)
    (f g : (Fin n → TripleVote) → ℝ) (hfg : ∀ x, f x ≤ g x) :
    tripleProductExpectation μ f ≤ tripleProductExpectation μ g := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (hfg x) (Finset.prod_nonneg (fun i _ => hμ (x i)))

private lemma tripleProductExpectation_succ {n : ℕ} (μ : TripleVote → ℝ)
    (f : (Fin (n + 1) → TripleVote) → ℝ) :
    tripleProductExpectation μ f = tripleProductExpectation μ
      (fun x : Fin n → TripleVote => ∑ v : TripleVote, μ v * f (Fin.cons v x)) := by
  unfold tripleProductExpectation
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => TripleVote)),
    Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  change (∏ i : Fin (n + 1), μ ((Fin.cons v x : Fin (n + 1) → TripleVote) i)) *
    f (Fin.cons v x) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private lemma cubeAverage_head_mean {n : ℕ} (f : BooleanCube (n + 1) → ℝ) :
    cubeAverage f = cubeAverage (fun x => (f (Fin.cons false x) + f (Fin.cons true x)) / 2) := by
  rw [cubeAverage_succ, cubeAverage_div_const, cubeAverage_add]

private lemma star_reverse_product (m n : ℕ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 - 1 / (2 : ℝ) ^ m) (f g h : BooleanCube n → ℝ)
    (hf : ∀ a, 0 ≤ f a) (hg : ∀ a, 0 ≤ g a) (hh : ∀ a, 0 ≤ h a) :
    cubeAverage f ^ (2 ^ m) * cubeAverage g ^ (2 ^ m) * cubeAverage h ^ (2 ^ m) ≤
      tripleProductExpectation (starBitWeight r) (fun x : Fin n → TripleVote =>
        f (fun i => (x i).1) ^ (2 ^ m) * g (fun i => (x i).2.1) ^ (2 ^ m) *
          h (fun i => (x i).2.2) ^ (2 ^ m)) := by
  induction n with
  | zero =>
    have h0 : ∀ x y : BooleanCube 0, x = y := fun x y => Subsingleton.elim _ _
    have hfc : f = fun _ => f default := funext (fun x => congrArg f (h0 x default))
    have hgc : g = fun _ => g default := funext (fun x => congrArg g (h0 x default))
    have hhc : h = fun _ => h default := funext (fun x => congrArg h (h0 x default))
    rw [hfc, hgc, hhc]
    simp [cubeAverage, tripleProductExpectation, BooleanCube]
  | succ n ih =>
    let f' : BooleanCube n → ℝ := fun x => (f (Fin.cons false x) + f (Fin.cons true x)) / 2
    let g' : BooleanCube n → ℝ := fun x => (g (Fin.cons false x) + g (Fin.cons true x)) / 2
    let h' : BooleanCube n → ℝ := fun x => (h (Fin.cons false x) + h (Fin.cons true x)) / 2
    have hf' : ∀ x, 0 ≤ f' x := fun x => div_nonneg (add_nonneg (hf _) (hf _)) (by norm_num)
    have hg' : ∀ x, 0 ≤ g' x := fun x => div_nonneg (add_nonneg (hg _) (hg _)) (by norm_num)
    have hh' : ∀ x, 0 ≤ h' x := fun x => div_nonneg (add_nonneg (hh _) (hh _)) (by norm_num)
    rw [cubeAverage_head_mean f, cubeAverage_head_mean g, cubeAverage_head_mean h]
    apply (ih f' g' h' hf' hg' hh').trans
    rw [tripleProductExpectation_succ]
    apply tripleProductExpectation_mono
    · apply starBitWeight_nonneg r hr0
      have hp : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
      linarith
    · intro x
      have hb := star_reverse_one m r hr0 hr
        (fun a => f (Fin.cons a (fun i => (x i).1)))
        (fun b => g (Fin.cons b (fun i => (x i).2.1)))
        (fun c => h (Fin.cons c (fun i => (x i).2.2)))
        (fun a => hf _) (fun b => hg _) (fun c => hh _)
      convert hb using 1
      apply Finset.sum_congr rfl
      intro v _
      have he1 : (fun i : Fin (n + 1) => ((Fin.cons v x : Fin (n + 1) → TripleVote) i).1) =
          Fin.cons v.1 (fun i => (x i).1) := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      have he2 : (fun i : Fin (n + 1) => ((Fin.cons v x : Fin (n + 1) → TripleVote) i).2.1) =
          Fin.cons v.2.1 (fun i => (x i).2.1) := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      have he3 : (fun i : Fin (n + 1) => ((Fin.cons v x : Fin (n + 1) → TripleVote) i).2.2) =
          Fin.cons v.2.2 (fun i => (x i).2.2) := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      rw [he1, he2, he3]
      ring

private lemma finite_tournament_ranking {k : ℕ} (r : Fin k → Fin k → Prop)
    (hirr : ∀ a, ¬ r a a)
    (htrans : ∀ a b c, r a b → r b c → r a c)
    (htotal : ∀ a b, r a b ∨ a = b ∨ r b a) :
    ∃ p : Ranking k, ∀ a b, r a b ↔ p a < p b := by
  let o : MathlibExt.Order.StrictTotalOrder (Fin k) :=
    ⟨r, hirr, fun h₁ h₂ => htrans _ _ _ h₁ h₂,
      fun hne => (htotal _ _).imp id (fun h => h.resolve_left hne)⟩
  exact ⟨(rankingEquivStrictTotalOrder k).symm o,
    fun a b => (rankingEquivStrictTotalOrder_symm_apply_lt_iff o a b).symm⟩

private def socialPreference {k : ℕ} (o : SocialOutcome k) (a b : Fin k) : Prop :=
  if h : a < b then o ⟨(a, b), h⟩ = true
  else if h : b < a then o ⟨(b, a), h⟩ = false else False

private lemma socialPreference_irrefl {k : ℕ} (o : SocialOutcome k) (a : Fin k) :
    ¬ socialPreference o a a := by simp [socialPreference]

private lemma socialPreference_total {k : ℕ} (o : SocialOutcome k) (a b : Fin k) :
    socialPreference o a b ∨ a = b ∨ socialPreference o b a := by
  rcases lt_trichotomy a b with hab | hab | hab
  · by_cases h : o ⟨(a, b), hab⟩ = true
    · exact Or.inl (by simp [socialPreference, hab, h])
    · exact Or.inr (Or.inr (by simp [socialPreference, hab, not_lt_of_ge hab.le, h]))
  · exact Or.inr (Or.inl hab)
  · by_cases h : o ⟨(b, a), hab⟩ = true
    · exact Or.inr (Or.inr (by simp [socialPreference, hab, h]))
    · exact Or.inl (by simp [socialPreference, hab, not_lt_of_ge hab.le, h])

private lemma socialPreference_asymm {k : ℕ} (o : SocialOutcome k) (a b : Fin k)
    (h : socialPreference o a b) : ¬ socialPreference o b a := by
  rcases lt_trichotomy a b with hab | hab | hab
  · simp [socialPreference, hab, not_lt_of_ge hab.le] at h ⊢
    simp [h]
  · subst b
    exact False.elim (socialPreference_irrefl o a h)
  · simp [socialPreference, hab, not_lt_of_ge hab.le] at h ⊢
    simp [h]

private lemma socialPreference_rankingOutcome {k : ℕ} (r : Ranking k) (a b : Fin k) :
    socialPreference (rankingOutcome r) a b ↔ r a < r b := by
  rcases lt_trichotomy a b with hab | hab | hab
  · simp [socialPreference, hab, rankingOutcome]
  · subst b
    simp [socialPreference]
  · have hr : r a ≠ r b := fun he => (ne_of_gt hab) (r.injective he)
    simpa [socialPreference, hab, not_lt_of_ge hab.le, rankingOutcome] using
      (show r a ≤ r b ↔ r a < r b from ⟨fun hle => lt_of_le_of_ne hle hr, le_of_lt⟩)

private lemma transitiveOutcome_iff_socialPreference {k : ℕ} (o : SocialOutcome k) :
    TransitiveOutcome o ↔
      ∀ a b c, socialPreference o a b → socialPreference o b c → socialPreference o a c := by
  constructor
  · rintro ⟨p, rfl⟩ a b c hab hbc
    exact (socialPreference_rankingOutcome p a c).mpr
      (lt_trans ((socialPreference_rankingOutcome p a b).mp hab)
        ((socialPreference_rankingOutcome p b c).mp hbc))
  · intro ht
    obtain ⟨p, hp⟩ := finite_tournament_ranking (socialPreference o)
      (socialPreference_irrefl o) ht (socialPreference_total o)
    refine ⟨p, ?_⟩
    funext q
    have hq := hp q.val.1 q.val.2
    simp only [socialPreference, q.property, dite_true] at hq
    unfold rankingOutcome
    cases ho : o q
    · have hn : ¬ p q.val.1 < p q.val.2 := fun h => Bool.false_ne_true (ho.symm.trans (hq.mpr h))
      simp [hn]
    · have hy : p q.val.1 < p q.val.2 := hq.mp ho
      simp [hy]

private lemma tournament_transitive_of_no_cycle {k : ℕ} (o : SocialOutcome k)
    (hcycle : ∀ a b c, ¬ (socialPreference o a b ∧ socialPreference o b c ∧ socialPreference o c a)) :
    TransitiveOutcome o := by
  apply (transitiveOutcome_iff_socialPreference o).mpr
  intro a b c hab hbc
  rcases socialPreference_total o a c with hac | hac | hca
  · exact hac
  · subst c
    exact False.elim (socialPreference_asymm o a b hab hbc)
  · exact False.elim (hcycle a b c ⟨hab, hbc, hca⟩)

private lemma minimum_atom_scaled_le {k : ℕ} (μ : Ranking k → ℝ) (β α : ℝ)
    (hsum : (∑ r : Ranking k, μ r) = 1) (hmin : ∀ r, β ≤ μ r)
    (hscale : α = (k.factorial : ℝ) * β / 6) : α ≤ 1 / 6 := by
  have h : (∑ _r : Ranking k, β) ≤ ∑ r : Ranking k, μ r :=
    Finset.sum_le_sum (fun r _ => hmin r)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, hsum] at h
  rw [hscale]
  exact div_le_div_of_nonneg_right h (by norm_num)

private lemma profileProbability_union_le {k n : ℕ} (μ : Ranking k → ℝ)
    (hμ : ∀ r, 0 ≤ μ r) (E H : Profile k n → Prop) :
    profileProbability μ (fun x => E x ∨ H x) ≤
      profileProbability μ E + profileProbability μ H := by
  classical
  simp only [profileProbability, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  have hw : 0 ≤ ∏ i : Fin n, μ (x i) := Finset.prod_nonneg (fun i _ => hμ (x i))
  by_cases he : E x <;> by_cases hh : H x <;> simp [he, hh, hw]

private lemma profileProbability_exists_finset_le {ι : Type*} {k n : ℕ} (s : Finset ι)
    (μ : Ranking k → ℝ) (hμ : ∀ r, 0 ≤ μ r) (E : ι → Profile k n → Prop) :
    profileProbability μ (fun x => ∃ i ∈ s, E i x) ≤ ∑ i ∈ s, profileProbability μ (E i) := by
  classical
  induction s using Finset.induction with
  | empty => simp [profileProbability]
  | @insert i s his ih =>
    have he : profileProbability μ (fun x => ∃ j ∈ insert i s, E j x) =
        profileProbability μ (fun x => E i x ∨ ∃ j ∈ s, E j x) := by
      apply profileProbability_congr
      intro x
      simp
    rw [he, Finset.sum_insert his]
    exact (profileProbability_union_le μ hμ _ _).trans (add_le_add_right ih _)

private lemma constitutionDistance_union_bound {k n : ℕ} (μ : Ranking k → ℝ)
    (hμ : ∀ r, 0 ≤ μ r) (F G : Constitution k n) :
    constitutionDistance μ F G ≤
      ∑ p : AlternativePair k, profileProbability μ (fun x => F x p ≠ G x p) := by
  classical
  unfold constitutionDistance
  have he : profileProbability μ (fun x => F x ≠ G x) =
      profileProbability μ (fun x => ∃ p ∈ (Finset.univ : Finset (AlternativePair k)), F x p ≠ G x p) := by
    apply profileProbability_congr
    intro x
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hx
      by_contra hn
      exact hx (funext (fun p => not_not.mp (not_exists.mp hn p)))
    · rintro ⟨p, hp⟩ he
      exact hp (congrFun he p)
  rw [he]
  exact profileProbability_exists_finset_le Finset.univ μ hμ _

private lemma sum_finset_succ {n : ℕ} (f : Finset (Fin (n + 1)) → ℝ) :
    (∑ S : Finset (Fin (n + 1)), f S) =
      (∑ S : Finset (Fin n), f (S.map (Fin.succEmb n))) +
      ∑ S : Finset (Fin n), f (insert 0 (S.map (Fin.succEmb n))) := by
  classical
  have hzero : (0 : Fin (n + 1)) ∉ (Finset.univ : Finset (Fin n)).map (Fin.succEmb n) := by simp
  have hu : (Finset.univ : Finset (Fin (n + 1))) =
      insert 0 ((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)) := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp
  have hm : (((Finset.univ : Finset (Fin n)).map (Fin.succEmb n)).powerset) =
      (Finset.univ : Finset (Finset (Fin n))).image (fun S => S.map (Fin.succEmb n)) := by
    simp only [Finset.map_eq_image, Finset.powerset_image, Finset.powerset_univ]
  rw [← Finset.powerset_univ, hu, Finset.sum_powerset_insert hzero, hm]
  rw [Finset.sum_image, Finset.sum_image]
  · intro S _ T _ he
    exact Finset.map_injective _ he
  · intro S _ T _ he
    exact Finset.map_injective _ he

private noncomputable def tensorAverage {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (f : (Fin n → A) → ℝ) : ℝ :=
  ∑ x : Fin n → A, (∏ i : Fin n, μ i (x i)) * f x

private lemma tensorAverage_const {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i, (∑ a, μ i a) = 1) (c : ℝ) :
    tensorAverage μ (fun _ => c) = c := by
  classical
  unfold tensorAverage
  rw [← Finset.sum_mul, ← Fintype.prod_sum]
  simp [hμ]

private lemma tensorAverage_nonneg {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (f : (Fin n → A) → ℝ)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ tensorAverage μ f := by
  apply Finset.sum_nonneg
  intro x _
  exact mul_nonneg (Finset.prod_nonneg (fun i _ => hμ i (x i))) (hf x)

private lemma tensorAverage_add {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (f g : (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => f x + g x) = tensorAverage μ f + tensorAverage μ g := by
  simp only [tensorAverage, mul_add, Finset.sum_add_distrib]

private lemma tensorAverage_mul_const {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (f : (Fin n → A) → ℝ) (c : ℝ) :
    tensorAverage μ (fun x => f x * c) = tensorAverage μ f * c := by
  simp only [tensorAverage, ← mul_assoc, Finset.sum_mul]

private lemma tensorAverage_sum {A ι : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (s : Finset ι) (f : ι → (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => ∑ j ∈ s, f j x) = ∑ j ∈ s, tensorAverage μ (f j) := by
  unfold tensorAverage
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

private lemma tensorAverage_mono {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (f g : (Fin n → A) → ℝ)
    (hf : ∀ x, f x ≤ g x) : tensorAverage μ f ≤ tensorAverage μ g := by
  apply Finset.sum_le_sum
  intro x _
  exact mul_le_mul_of_nonneg_left (hf x) (Finset.prod_nonneg (fun i _ => hμ i (x i)))

private lemma tensorAverage_mono_on_support {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (f g : (Fin n → A) → ℝ)
    (hf : ∀ x, (∀ i, μ i (x i) ≠ 0) → f x ≤ g x) : tensorAverage μ f ≤ tensorAverage μ g := by
  classical
  apply Finset.sum_le_sum
  intro x _
  by_cases hx : ∀ i, μ i (x i) ≠ 0
  · exact mul_le_mul_of_nonneg_left (hf x hx) (Finset.prod_nonneg (fun i _ => hμ i (x i)))
  · obtain ⟨i, hi⟩ := not_forall.mp hx
    have hz : (∏ j, μ j (x j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (not_not.mp hi)
    simp only [hz, zero_mul, le_refl]

private lemma tensorAverage_succ {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin (n + 1) → A → ℝ) (f : (Fin (n + 1) → A) → ℝ) :
    tensorAverage μ f = tensorAverage (fun i : Fin n => μ i.succ)
      (fun x : Fin n → A => ∑ a : A, μ 0 a * f (Fin.cons a x)) := by
  unfold tensorAverage
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => A)),
    Fintype.sum_prod_type_right]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  change (∏ i : Fin (n + 1), μ i ((Fin.cons a x : Fin (n + 1) → A) i)) * f (Fin.cons a x) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private lemma multilinearEval_succ {n : ℕ} (c : Finset (Fin (n + 1)) → ℝ)
    (a : ℝ) (z : Fin n → ℝ) :
    multilinearEval c (Fin.cons a z) =
      multilinearEval (fun S => c (S.map (Fin.succEmb n))) z +
        a * multilinearEval (fun S => c (insert 0 (S.map (Fin.succEmb n)))) z := by
  classical
  unfold multilinearEval
  rw [sum_finset_succ, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro S _
    simp
  · apply Finset.sum_congr rfl
    intro S _
    simp [Finset.prod_insert]
    ring

private lemma weighted_energy_succ {n : ℕ} (q : ℝ) (c : Finset (Fin (n + 1)) → ℝ) :
    (∑ S : Finset (Fin (n + 1)), q ^ S.card * c S ^ 2) =
      (∑ S : Finset (Fin n), q ^ S.card * c (S.map (Fin.succEmb n)) ^ 2) +
      q * (∑ S : Finset (Fin n), q ^ S.card * c (insert 0 (S.map (Fin.succEmb n))) ^ 2) := by
  classical
  rw [sum_finset_succ, Finset.mul_sum]
  congr 1
  · simp
  · apply Finset.sum_congr rfl
    intro S _
    simp [Finset.card_insert_of_notMem, pow_succ]
    ring

private lemma finite_integral_cauchy {A : Type*} [Fintype A] (μ : A → ℝ) (hμ : ∀ a, 0 ≤ μ a)
    (f g : A → ℝ) :
    (∑ a, μ a * f a * g a) ^ 2 ≤ (∑ a, μ a * f a ^ 2) * (∑ a, μ a * g a ^ 2) := by
  have hs (a : A) : Real.sqrt (μ a) ^ 2 = μ a := Real.sq_sqrt (hμ a)
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun a => Real.sqrt (μ a) * f a) (fun a => Real.sqrt (μ a) * g a)
  have he (a : A) : (Real.sqrt (μ a) * f a) * (Real.sqrt (μ a) * g a) = μ a * f a * g a := by
    calc
      _ = Real.sqrt (μ a) ^ 2 * f a * g a := by ring
      _ = _ := by rw [hs]
  simp only [he, mul_pow, hs] at h
  exact h

private lemma tensorAverage_cauchy {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (f g : (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => f x * g x) ^ 2 ≤
      tensorAverage μ (fun x => f x ^ 2) * tensorAverage μ (fun x => g x ^ 2) := by
  unfold tensorAverage
  simpa only [mul_assoc] using finite_integral_cauchy (fun x => ∏ i, μ i (x i))
    (fun x => Finset.prod_nonneg (fun i _ => hμ i (x i))) f g

private lemma tensor_multilinear_fourth {A : Type*} [Fintype A] (n : ℕ)
    (μ : Fin n → A → ℝ) (X : Fin n → A → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (hthird : ∀ i, (∑ a, μ i a * X i a ^ 3) = 0)
    (hfourth : ∀ i, (∑ a, μ i a * X i a ^ 4) ≤ 3)
    (c : Finset (Fin n) → ℝ) :
    tensorAverage μ (fun x => multilinearEval c (fun i => X i (x i)) ^ 4) ≤
      (∑ S : Finset (Fin n), (3 : ℝ) ^ S.card * c S ^ 2) ^ 2 := by
  classical
  induction n with
  | zero =>
    have hd : (default : Finset (Fin 0)) = ∅ := Subsingleton.elim _ _
    simp only [tensorAverage, multilinearEval, Finset.univ_unique, Finset.sum_singleton,
      Fin.prod_univ_zero, one_mul]
    rw [hd]
    simp only [Finset.prod_empty, mul_one, Finset.card_empty, pow_zero, one_mul]
    nlinarith only [sq_nonneg ((c ∅) ^ 2)]
  | succ n ih =>
    let c0 : Finset (Fin n) → ℝ := fun S => c (S.map (Fin.succEmb n))
    let c1 : Finset (Fin n) → ℝ := fun S => c (insert 0 (S.map (Fin.succEmb n)))
    let f : (Fin n → A) → ℝ := fun x => multilinearEval c0 (fun i => X i.succ (x i))
    let g : (Fin n → A) → ℝ := fun x => multilinearEval c1 (fun i => X i.succ (x i))
    let E0 := ∑ S : Finset (Fin n), (3 : ℝ) ^ S.card * c0 S ^ 2
    let E1 := ∑ S : Finset (Fin n), (3 : ℝ) ^ S.card * c1 S ^ 2
    have hE0 : 0 ≤ E0 := Finset.sum_nonneg (fun S _ => by positivity)
    have hE1 : 0 ≤ E1 := Finset.sum_nonneg (fun S _ => by positivity)
    have hf := ih (fun i => μ i.succ) (fun i => X i.succ) (fun i => hμ i.succ)
      (fun i => hsum i.succ) (fun i => hmean i.succ) (fun i => hsecond i.succ)
      (fun i => hthird i.succ) (fun i => hfourth i.succ) c0
    have hg := ih (fun i => μ i.succ) (fun i => X i.succ) (fun i => hμ i.succ)
      (fun i => hsum i.succ) (fun i => hmean i.succ) (fun i => hsecond i.succ)
      (fun i => hthird i.succ) (fun i => hfourth i.succ) c1
    change tensorAverage (fun i => μ i.succ) (fun x => f x ^ 4) ≤ E0 ^ 2 at hf
    change tensorAverage (fun i => μ i.succ) (fun x => g x ^ 4) ≤ E1 ^ 2 at hg
    have hfg : tensorAverage (fun i => μ i.succ) (fun x => f x ^ 2 * g x ^ 2) ≤ E0 * E1 := by
      have hc := tensorAverage_cauchy (fun i => μ i.succ) (fun i => hμ i.succ)
        (fun x => f x ^ 2) (fun x => g x ^ 2)
      have he : ∀ z : ℝ, (z ^ 2) ^ 2 = z ^ 4 := by intro z; ring
      simp only [he] at hc
      have hm := mul_le_mul hf hg
        (tensorAverage_nonneg _ (fun i => hμ i.succ) _ (fun x => by positivity)) (sq_nonneg E0)
      nlinarith [mul_nonneg hE0 hE1]
    have ht (x : Fin n → A) :
        (∑ a : A, μ 0 a * multilinearEval c (fun i => X i ((Fin.cons a x : Fin (n + 1) → A) i)) ^ 4) ≤
          f x ^ 4 + 6 * (f x ^ 2 * g x ^ 2) + 3 * g x ^ 4 := by
      have hp (a : A) : (fun i => X i ((Fin.cons a x : Fin (n + 1) → A) i)) =
          Fin.cons (X 0 a) (fun i => X i.succ (x i)) := by
        funext i
        exact Fin.cases rfl (fun j => rfl) i
      simp only [hp, multilinearEval_succ]
      change (∑ a : A, μ 0 a * (f x + X 0 a * g x) ^ 4) ≤ _
      have he (a : A) : μ 0 a * (f x + X 0 a * g x) ^ 4 =
          μ 0 a * f x ^ 4 + 4 * f x ^ 3 * g x * (μ 0 a * X 0 a) +
            6 * f x ^ 2 * g x ^ 2 * (μ 0 a * X 0 a ^ 2) +
            4 * f x * g x ^ 3 * (μ 0 a * X 0 a ^ 3) +
            g x ^ 4 * (μ 0 a * X 0 a ^ 4) := by ring
      simp_rw [he, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum,
        hsum, hmean, hsecond, hthird]
      have hh := mul_le_mul_of_nonneg_left (hfourth 0) (pow_nonneg (sq_nonneg (g x)) 2)
      nlinarith
    rw [weighted_energy_succ, tensorAverage_succ]
    change _ ≤ (E0 + 3 * E1) ^ 2
    apply (tensorAverage_mono _ (fun i => hμ i.succ) _ _ ht).trans
    simp only [tensorAverage_add]
    have he6 : tensorAverage (fun i => μ i.succ) (fun x => 6 * (f x ^ 2 * g x ^ 2)) =
        6 * tensorAverage (fun i => μ i.succ) (fun x => f x ^ 2 * g x ^ 2) := by
      simp only [tensorAverage, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    have he3 : tensorAverage (fun i => μ i.succ) (fun x => 3 * g x ^ 4) =
        3 * tensorAverage (fun i => μ i.succ) (fun x => g x ^ 4) := by
      simp only [tensorAverage, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      ring
    rw [he6, he3]
    nlinarith [sq_nonneg E1]

private lemma tensorAverage_prod {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (f : Fin n → A → ℝ) :
    tensorAverage μ (fun x => ∏ i : Fin n, f i (x i)) = ∏ i : Fin n, ∑ a, μ i a * f i a := by
  classical
  unfold tensorAverage
  simp only [← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun (i : Fin n) (a : A) => μ i a * f i a)).symm

private lemma tensorAverage_const_mul {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (c : ℝ) (f : (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => c * f x) = c * tensorAverage μ f := by
  simp only [mul_comm c, tensorAverage_mul_const]

private lemma tensorAverage_sub {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (f g : (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => f x - g x) = tensorAverage μ f - tensorAverage μ g := by
  simp [tensorAverage, mul_sub, Finset.sum_sub_distrib]

private lemma tensorAverage_abs {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a) (f : (Fin n → A) → ℝ) :
    |tensorAverage μ f| ≤ tensorAverage μ (fun x => |f x|) := by
  unfold tensorAverage
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [abs_mul, abs_of_nonneg (Finset.prod_nonneg (fun i _ => hμ i (x i)))]

private lemma tensor_monomial_inner {A : Type*} [Fintype A] {n : ℕ}
    (μ X : Fin n → A → ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (S T : Finset (Fin n)) :
    tensorAverage μ (fun x => (∏ i ∈ S, X i (x i)) * (∏ i ∈ T, X i (x i))) =
      if S = T then 1 else 0 := by
  classical
  have he : (fun x : Fin n → A => (∏ i ∈ S, X i (x i)) * (∏ i ∈ T, X i (x i))) =
      (fun x : Fin n → A => ∏ i : Fin n,
        (if i ∈ S then X i (x i) else 1) * (if i ∈ T then X i (x i) else 1)) := by
    funext x
    rw [Finset.prod_mul_distrib]
    simp
  rw [he, tensorAverage_prod μ (fun (i : Fin n) (a : A) =>
    (if i ∈ S then X i a else 1) * (if i ∈ T then X i a else 1))]
  by_cases hST : S = T
  · subst T
    rw [ite_eq_left rfl]
    have hi (i : Fin n) : (∑ a, μ i a *
        ((if i ∈ S then X i a else 1) * (if i ∈ S then X i a else 1))) = 1 := by
      by_cases his : i ∈ S
      · simpa [his, pow_two] using hsecond i
      · simpa [his] using hsum i
    simp only [hi, Finset.prod_const_one]
  · rw [ite_eq_right hST]
    obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hn
      apply hST
      ext i
      have hi := not_exists.mp hn i
      tauto
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩
    · simpa [hiS, hiT] using hmean i
    · simpa [hiS, hiT] using hmean i

private lemma tensor_multilinear_parseval {A : Type*} [Fintype A] {n : ℕ}
    (μ X : Fin n → A → ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (c d : Finset (Fin n) → ℝ) :
    tensorAverage μ (fun x => multilinearEval c (fun i => X i (x i)) *
      multilinearEval d (fun i => X i (x i))) = ∑ S, c S * d S := by
  classical
  unfold multilinearEval
  simp_rw [Finset.sum_mul, Finset.mul_sum, tensorAverage_sum]
  apply Finset.sum_congr rfl
  intro S _
  have he (T : Finset (Fin n)) :
      tensorAverage μ (fun x => c S * (∏ i ∈ S, X i (x i)) * (d T * ∏ i ∈ T, X i (x i))) =
        c S * d T * (if S = T then 1 else 0) := by
    rw [show (fun x : Fin n → A => c S * (∏ i ∈ S, X i (x i)) * (d T * ∏ i ∈ T, X i (x i))) =
      (fun x : Fin n → A => (c S * d T) * ((∏ i ∈ S, X i (x i)) * (∏ i ∈ T, X i (x i)))) by
        funext x; ring]
    rw [tensorAverage_const_mul, tensor_monomial_inner μ X hsum hmean hsecond]
  simp only [he]
  simp

private lemma finite_integral_third {A : Type*} [Fintype A] (μ : A → ℝ)
    (hμ : ∀ a, 0 ≤ μ a) (f : A → ℝ) :
    (∑ a, μ a * |f a| ^ 3) ^ 2 ≤ (∑ a, μ a * f a ^ 2) * (∑ a, μ a * f a ^ 4) := by
  have h := finite_integral_cauchy μ hμ (fun a => |f a|) (fun a => f a ^ 2)
  have he (a : A) : μ a * |f a| * f a ^ 2 = μ a * |f a| ^ 3 := by
    rw [← sq_abs]
    ring
  have hp (a : A) : (f a ^ 2) ^ 2 = f a ^ 4 := by ring
  simpa only [he, sq_abs, hp] using h

private lemma finite_multilinear_third {A : Type*} [Fintype A] {n : ℕ}
    (μ X : Fin n → A → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (hthird : ∀ i, (∑ a, μ i a * X i a ^ 3) = 0)
    (hfourth : ∀ i, (∑ a, μ i a * X i a ^ 4) ≤ 3)
    (c : Finset (Fin n) → ℝ) (d : ℕ) (hdeg : ∀ S, d < S.card → c S = 0) :
    tensorAverage μ (fun x => |multilinearEval c (fun i => X i (x i))| ^ 3) ≤
      (3 : ℝ) ^ d * coefficientEnergy c * Real.sqrt (coefficientEnergy c) := by
  classical
  let P : (Fin n → A) → ℝ := fun x => multilinearEval c (fun i => X i (x i))
  have hE : 0 ≤ coefficientEnergy c := Finset.sum_nonneg (fun S _ => sq_nonneg _)
  have h4 := tensor_multilinear_fourth n μ X hμ hsum hmean hsecond hthird hfourth c
  have he : tensorAverage μ (fun x => P x ^ 2) = coefficientEnergy c := by
    simpa [pow_two, coefficientEnergy, P] using tensor_multilinear_parseval μ X hsum hmean hsecond c c
  have h3 := finite_integral_third (fun x : Fin n → A => ∏ i, μ i (x i))
    (fun x => Finset.prod_nonneg (fun i _ => hμ i (x i))) P
  change tensorAverage μ (fun x => |P x| ^ 3) ^ 2 ≤
    tensorAverage μ (fun x => P x ^ 2) * tensorAverage μ (fun x => P x ^ 4) at h3
  rw [he] at h3
  have hb : (∑ S, (3 : ℝ) ^ S.card * c S ^ 2) ≤ (3 : ℝ) ^ d * coefficientEnergy c := by
    unfold coefficientEnergy
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    by_cases hd : S.card ≤ d
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) hd) (sq_nonneg _)
    · rw [hdeg S (lt_of_not_ge hd)]
      simp
  have hb0 : 0 ≤ ∑ S, (3 : ℝ) ^ S.card * c S ^ 2 := Finset.sum_nonneg (fun S _ => by positivity)
  have h4' : tensorAverage μ (fun x => P x ^ 4) ≤ ((3 : ℝ) ^ d * coefficientEnergy c) ^ 2 :=
    h4.trans (pow_le_pow_left₀ hb0 hb 2)
  have hm := mul_le_mul_of_nonneg_left h4' hE
  have hsqrt := Real.sq_sqrt hE
  have hr : 0 ≤ (3 : ℝ) ^ d * coefficientEnergy c * Real.sqrt (coefficientEnergy c) := by positivity
  have hs : ((3 : ℝ) ^ d * coefficientEnergy c * Real.sqrt (coefficientEnergy c)) ^ 2 =
      coefficientEnergy c * ((3 : ℝ) ^ d * coefficientEnergy c) ^ 2 := by
    rw [mul_pow, hsqrt]
    ring
  change tensorAverage μ (fun x => |P x| ^ 3) ≤ _
  nlinarith

private lemma coefficientInfluence_nonneg {n : ℕ} (c : Finset (Fin n) → ℝ) (i : Fin n) :
    0 ≤ coefficientInfluence c i := by
  classical
  apply Finset.sum_nonneg
  intro S _
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

private lemma coefficientInfluence_sum {n : ℕ} (c : Finset (Fin n) → ℝ) (d : ℕ)
    (hdeg : ∀ S, d < S.card → c S = 0) :
    (∑ i : Fin n, coefficientInfluence c i) ≤ (d : ℝ) * coefficientEnergy c := by
  classical
  unfold coefficientInfluence coefficientEnergy
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  have he : (∑ i : Fin n, if i ∈ S then c S ^ 2 else 0) = (S.card : ℝ) * c S ^ 2 := by simp
  rw [he]
  by_cases hS : S.card ≤ d
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) (sq_nonneg _)
  · rw [hdeg S (lt_of_not_ge hS)]
    simp

private lemma finite_influence_sqrt_sum {n : ℕ} (c : Finset (Fin n) → ℝ) (d : ℕ) (τ : ℝ)
    (hdeg : ∀ S, d < S.card → c S = 0) (hτ : ∀ i, coefficientInfluence c i ≤ τ) :
    (∑ i : Fin n, coefficientInfluence c i * Real.sqrt (coefficientInfluence c i)) ≤
      (d : ℝ) * coefficientEnergy c * Real.sqrt τ := by
  calc
    _ ≤ ∑ i : Fin n, coefficientInfluence c i * Real.sqrt τ := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hτ i)) (coefficientInfluence_nonneg c i)
    _ = (∑ i : Fin n, coefficientInfluence c i) * Real.sqrt τ := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right (coefficientInfluence_sum c d hdeg) (Real.sqrt_nonneg _)

private lemma coefficientEnergy_cauchy {n : ℕ} (c d : Finset (Fin n) → ℝ) :
    (∑ S, |c S * d S|) ≤ Real.sqrt (coefficientEnergy c) * Real.sqrt (coefficientEnergy d) := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt (Finset.univ : Finset (Finset (Fin n)))
    (fun S => |c S|) (fun S => |d S|)
  simpa only [← abs_mul, sq_abs, coefficientEnergy] using h

private lemma tensorAverage_update_coordinate {A : Type*} [Fintype A] {n : ℕ}
    (μ ν : Fin n → A → ℝ) (i : Fin n) (hμν : ∀ j, j ≠ i → μ j = ν j)
    (hsumμ : (∑ a, μ i a) = 1) (hsumν : (∑ a, ν i a) = 1)
    (f : (Fin n → A) → ℝ) :
    tensorAverage μ f - tensorAverage ν f = tensorAverage μ
      (fun x => (∑ a, μ i a * f (Function.update x i a)) -
        ∑ a, ν i a * f (Function.update x i a)) := by
  classical
  obtain _ | n := n
  · exact Fin.elim0 i
  · have hsplit (w : Fin (n + 1) → A → ℝ) (g : (Fin (n + 1) → A) → ℝ) :
        tensorAverage w g = tensorAverage (fun j : Fin n => w (i.succAbove j))
          (fun x => ∑ a, w i a * g (i.insertNth a x)) := by
      unfold tensorAverage
      rw [← Equiv.sum_comp (i.insertNthEquiv (fun _ : Fin (n + 1) => A)),
        Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change (∏ j : Fin (n + 1), w j ((i.insertNth a x : Fin (n + 1) → A) j)) *
        g (i.insertNth a x) = _
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    have ht : (fun j : Fin n => ν (i.succAbove j)) = fun j => μ (i.succAbove j) := by
      funext j
      exact (hμν _ (i.succAbove_ne j)).symm
    rw [hsplit μ f, hsplit ν f, ht, hsplit μ]
    rw [← tensorAverage_sub]
    congr 1
    funext x
    simp only [Fin.update_insertNth]
    rw [← Finset.sum_mul, hsumμ, one_mul]

private noncomputable def eraseCoefficient {n : ℕ} (c : Finset (Fin n) → ℝ) (i : Fin n)
    (S : Finset (Fin n)) : ℝ := if i ∈ S then 0 else c (insert i S)

private lemma eraseCoefficient_energy {n : ℕ} (c : Finset (Fin n) → ℝ) (i : Fin n) :
    coefficientEnergy (eraseCoefficient c i) = coefficientInfluence c i := by
  classical
  let e : Equiv.Perm (Finset (Fin n)) :=
    { toFun := fun S => if i ∈ S then S.erase i else insert i S
      invFun := fun S => if i ∈ S then S.erase i else insert i S
      left_inv := by
        intro S
        by_cases hi : i ∈ S
        · simp [hi, Finset.insert_erase hi]
        · simp [hi]
      right_inv := by
        intro S
        by_cases hi : i ∈ S
        · simp [hi, Finset.insert_erase hi]
        · simp [hi] }
  unfold coefficientEnergy coefficientInfluence
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro S _
  change (eraseCoefficient c i (if i ∈ S then S.erase i else insert i S)) ^ 2 = _
  by_cases hi : i ∈ S
  · simp [eraseCoefficient, hi, Finset.insert_erase hi]
  · simp [eraseCoefficient, hi]

private lemma eraseCoefficient_polynomial {n : ℕ} (c : Finset (Fin n) → ℝ) (i : Fin n)
    (x : Fin n → ℝ) :
    multilinearEval (eraseCoefficient c i) x =
      ∑ S, if i ∈ S then c S * ∏ j ∈ S.erase i, x j else 0 := by
  classical
  let e : Equiv.Perm (Finset (Fin n)) :=
    { toFun := fun S => if i ∈ S then S.erase i else insert i S
      invFun := fun S => if i ∈ S then S.erase i else insert i S
      left_inv := by
        intro S
        by_cases hi : i ∈ S
        · simp [hi, Finset.insert_erase hi]
        · simp [hi]
      right_inv := by
        intro S
        by_cases hi : i ∈ S
        · simp [hi, Finset.insert_erase hi]
        · simp [hi] }
  unfold multilinearEval
  rw [← Equiv.sum_comp e]
  apply Finset.sum_congr rfl
  intro S _
  change eraseCoefficient c i (if i ∈ S then S.erase i else insert i S) *
    (∏ j ∈ (if i ∈ S then S.erase i else insert i S), x j) = _
  by_cases hi : i ∈ S
  · simp [eraseCoefficient, hi, Finset.insert_erase hi]
  · simp [eraseCoefficient, hi]

private lemma eraseCoefficient_degree {n : ℕ} (c : Finset (Fin n) → ℝ) (d : ℕ)
    (hdeg : ∀ S, d < S.card → c S = 0) (i : Fin n) :
    ∀ S, d < S.card → eraseCoefficient c i S = 0 := by
  classical
  intro S hS
  unfold eraseCoefficient
  by_cases hi : i ∈ S
  · simp [hi]
  · rw [ite_eq_right hi]
    apply hdeg
    rw [Finset.card_insert_of_notMem hi]
    omega

private lemma finite_coordinate_replacement {A : Type*} [Fintype A] {n : ℕ}
    (μ ν X : Fin n → A → ℝ) (i : Fin n)
    (hμ : ∀ j a, 0 ≤ μ j a) (hν : ∀ j a, 0 ≤ ν j a)
    (hμν : ∀ j, j ≠ i → μ j = ν j)
    (hsumμ : ∀ j, (∑ a, μ j a) = 1) (hsumν : ∀ j, (∑ a, ν j a) = 1)
    (hmeanμ : ∀ j, (∑ a, μ j a * X j a) = 0)
    (hsecondμ : ∀ j, (∑ a, μ j a * X j a ^ 2) = 1)
    (hthirdμ : ∀ j, (∑ a, μ j a * X j a ^ 3) = 0)
    (hfourthμ : ∀ j, (∑ a, μ j a * X j a ^ 4) ≤ 3)
    (hmeanν : (∑ a, ν i a * X i a) = 0)
    (hsecondν : (∑ a, ν i a * X i a ^ 2) = 1)
    (habsμ : (∑ a, μ i a * |X i a| ^ 3) ≤ 2)
    (habsν : (∑ a, ν i a * |X i a| ^ 3) ≤ 2)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z, |iteratedDeriv 3 ψ z| ≤ B)
    (c : Finset (Fin n) → ℝ) (d : ℕ) (hdeg : ∀ S, d < S.card → c S = 0) :
    |tensorAverage μ (fun x => ψ (multilinearEval c (fun j => X j (x j)))) -
      tensorAverage ν (fun x => ψ (multilinearEval c (fun j => X j (x j))))| ≤
      B * (3 : ℝ) ^ d * coefficientInfluence c i * Real.sqrt (coefficientInfluence c i) := by
  classical
  let f : (Fin n → A) → ℝ := fun x => ψ (multilinearEval c (fun j => X j (x j)))
  let g : (Fin n → A) → ℝ := fun x =>
    multilinearEval (eraseCoefficient c i) (fun j => X j (x j))
  have hbound (x : Fin n → A) :
      |(∑ a, μ i a * f (Function.update x i a)) -
        ∑ a, ν i a * f (Function.update x i a)| ≤ B * |g x| ^ 3 := by
    let s := ∑ S : Finset (Fin n), if i ∈ S then 0 else c S * ∏ j ∈ S, X j (x j)
    have hsub (a : A) : f (Function.update x i a) = ψ (s + g x * X i a) := by
      dsimp [f]
      have he : (fun j => X j (Function.update x i a j)) =
          Function.update (fun j => X j (x j)) i (X i a) := by
        funext j
        by_cases hj : j = i
        · subst j
          simp
        · simp [Function.update_of_ne hj]
      rw [he, multilinearEval_update, ← eraseCoefficient_polynomial]
      dsimp [s, g]
      congr 1
      ring
    simp only [hsub]
    have h := discrete_replacement_bound (μ i) (ν i) (X i) (X i) (hμ i) (hν i)
      (hsumμ i) (hsumν i) ((hmeanμ i).trans hmeanν.symm) ((hsecondμ i).trans hsecondν.symm)
      ψ hψ B hB s (g x)
    have hnn : 0 ≤ B * |g x| ^ 3 := mul_nonneg hB0 (pow_nonneg (abs_nonneg _) _)
    apply h.trans
    have hh := mul_le_mul_of_nonneg_left (add_le_add habsμ habsν)
      (div_nonneg hnn (show (0 : ℝ) ≤ 6 by norm_num))
    nlinarith
  change |tensorAverage μ f - tensorAverage ν f| ≤ _
  rw [tensorAverage_update_coordinate μ ν i hμν (hsumμ i) (hsumν i)]
  apply (tensorAverage_abs μ hμ _).trans
  apply (tensorAverage_mono μ hμ _ _ hbound).trans
  rw [tensorAverage_const_mul]
  have hthird := finite_multilinear_third μ X hμ hsumμ hmeanμ hsecondμ hthirdμ hfourthμ
    (eraseCoefficient c i) d (eraseCoefficient_degree c d hdeg i)
  rw [eraseCoefficient_energy] at hthird
  have hh := mul_le_mul_of_nonneg_left hthird hB0
  change B * tensorAverage μ (fun x => |g x| ^ 3) ≤ _ at hh
  convert hh using 1
  ring

private lemma finite_invariance_bound {A : Type*} [Fintype A] {n : ℕ}
    (μ ν X : Fin n → A → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hsumμ : ∀ i, (∑ a, μ i a) = 1) (hsumν : ∀ i, (∑ a, ν i a) = 1)
    (hmeanμ : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecondμ : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (hthirdμ : ∀ i, (∑ a, μ i a * X i a ^ 3) = 0)
    (hfourthμ : ∀ i, (∑ a, μ i a * X i a ^ 4) ≤ 3)
    (hmeanν : ∀ i, (∑ a, ν i a * X i a) = 0)
    (hsecondν : ∀ i, (∑ a, ν i a * X i a ^ 2) = 1)
    (hthirdν : ∀ i, (∑ a, ν i a * X i a ^ 3) = 0)
    (hfourthν : ∀ i, (∑ a, ν i a * X i a ^ 4) ≤ 3)
    (habsμ : ∀ i, (∑ a, μ i a * |X i a| ^ 3) ≤ 2)
    (habsν : ∀ i, (∑ a, ν i a * |X i a| ^ 3) ≤ 2)
    (ψ : ℝ → ℝ) (hψ : ContDiff ℝ 3 ψ) (B : ℝ) (hB0 : 0 ≤ B)
    (hB : ∀ z, |iteratedDeriv 3 ψ z| ≤ B)
    (c : Finset (Fin n) → ℝ) (d : ℕ) (hdeg : ∀ S, d < S.card → c S = 0) (τ : ℝ)
    (hτ : ∀ i, coefficientInfluence c i ≤ τ) :
    |tensorAverage μ (fun x => ψ (multilinearEval c (fun j => X j (x j)))) -
      tensorAverage ν (fun x => ψ (multilinearEval c (fun j => X j (x j))))| ≤
      B * (3 : ℝ) ^ d * (d : ℝ) * coefficientEnergy c * Real.sqrt τ := by
  classical
  let f : (Fin n → A) → ℝ := fun x => ψ (multilinearEval c (fun j => X j (x j)))
  let w : Finset (Fin n) → Fin n → A → ℝ := fun s i => if i ∈ s then ν i else μ i
  have hs : ∀ s : Finset (Fin n), |tensorAverage μ f - tensorAverage (w s) f| ≤
      ∑ i ∈ s, B * (3 : ℝ) ^ d * coefficientInfluence c i * Real.sqrt (coefficientInfluence c i) := by
    intro s
    induction s using Finset.induction with
    | empty => simp [w]
    | @insert i s hi ih =>
      have hw0 : ∀ j a, 0 ≤ w s j a := by
        intro j a
        dsimp [w]
        split_ifs
        · exact hν j a
        · exact hμ j a
      have hw1 : ∀ j a, 0 ≤ w (insert i s) j a := by
        intro j a
        dsimp [w]
        split_ifs
        · exact hν j a
        · exact hμ j a
      have hws : ∀ j, (∑ a, w s j a) = 1 := by
        intro j
        by_cases hj : j ∈ s <;> simp [w, hj, hsumμ, hsumν]
      have hws' : ∀ j, (∑ a, w (insert i s) j a) = 1 := by
        intro j
        by_cases hj : j ∈ insert i s <;> simp [w, hj, hsumμ, hsumν]
      have hwmean : ∀ j, (∑ a, w s j a * X j a) = 0 := by
        intro j
        by_cases hj : j ∈ s <;> simp [w, hj, hmeanμ, hmeanν]
      have hwsecond : ∀ j, (∑ a, w s j a * X j a ^ 2) = 1 := by
        intro j
        by_cases hj : j ∈ s <;> simp [w, hj, hsecondμ, hsecondν]
      have hwthird : ∀ j, (∑ a, w s j a * X j a ^ 3) = 0 := by
        intro j
        by_cases hj : j ∈ s <;> simp [w, hj, hthirdμ, hthirdν]
      have hwfourth : ∀ j, (∑ a, w s j a * X j a ^ 4) ≤ 3 := by
        intro j
        by_cases hj : j ∈ s <;> simp [w, hj, hfourthμ, hfourthν]
      have hwne : ∀ j, j ≠ i → w s j = w (insert i s) j := by
        intro j hj
        simp [w, hj]
      have hstep := finite_coordinate_replacement (w s) (w (insert i s)) X i
        hw0 hw1 hwne hws hws' hwmean hwsecond hwthird hwfourth
        (by simpa [w] using hmeanν i) (by simpa [w] using hsecondν i)
        (by simpa [w, hi] using habsμ i) (by simpa [w] using habsν i)
        ψ hψ B hB0 hB c d hdeg
      change |tensorAverage (w s) f - tensorAverage (w (insert i s)) f| ≤ _ at hstep
      rw [Finset.sum_insert hi]
      have ht := abs_sub_le (tensorAverage μ f) (tensorAverage (w s) f)
        (tensorAverage (w (insert i s)) f)
      linarith
  have h := hs Finset.univ
  have hwu : w Finset.univ = ν := by funext i; simp [w]
  rw [hwu] at h
  apply h.trans
  have he : (∑ i : Fin n, B * (3 : ℝ) ^ d * coefficientInfluence c i *
      Real.sqrt (coefficientInfluence c i)) =
      B * (3 : ℝ) ^ d * (∑ i : Fin n, coefficientInfluence c i * Real.sqrt (coefficientInfluence c i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he]
  have hh := mul_le_mul_of_nonneg_left (finite_influence_sqrt_sum c d τ hdeg hτ)
    (mul_nonneg hB0 (pow_nonneg (show (0 : ℝ) ≤ 3 by norm_num) d))
  convert hh using 1
  ring

private lemma cube_linear_moments (n : ℕ) (a : Fin n → ℝ) :
    cubeAverage (fun x => ∑ i, a i * boolSign (x i)) = 0 ∧
    cubeAverage (fun x => (∑ i, a i * boolSign (x i)) ^ 2) = ∑ i, a i ^ 2 ∧
    cubeAverage (fun x => (∑ i, a i * boolSign (x i)) ^ 3) = 0 ∧
    cubeAverage (fun x => (∑ i, a i * boolSign (x i)) ^ 4) ≤ 3 * (∑ i, a i ^ 2) ^ 2 := by
  classical
  induction n with
  | zero => simp [cubeAverage_const]
  | succ n ih =>
    let b : Fin n → ℝ := fun i => a i.succ
    let f : BooleanCube n → ℝ := fun x => ∑ i, b i * boolSign (x i)
    have ih' := ih b
    have he (x : BooleanCube n) (u : Bool) :
        (∑ i : Fin (n + 1), a i * boolSign ((Fin.cons u x : BooleanCube (n + 1)) i)) =
          a 0 * boolSign u + f x := by
      rw [Fin.sum_univ_succ]
      rfl
    have avg (j : ℕ) : cubeAverage (fun x => (∑ i, a i * boolSign (x i)) ^ j) =
        cubeAverage (fun x => ((-a 0 + f x) ^ j + (a 0 + f x) ^ j) / 2) := by
      rw [cubeAverage_succ, ← cubeAverage_add, ← cubeAverage_div_const]
      congr 1
      funext x
      rw [he x false, he x true]
      norm_num [boolSign]
    have hm : cubeAverage (fun x => ∑ i, a i * boolSign (x i)) = 0 := by
      have h := avg 1
      simp only [pow_one] at h
      have hp : (fun x => (-a 0 + f x + (a 0 + f x)) / 2) = f := by funext x; ring
      rw [hp] at h
      exact h.trans ih'.1
    have h2 : cubeAverage (fun x => (∑ i, a i * boolSign (x i)) ^ 2) = ∑ i, a i ^ 2 := by
      rw [avg 2, Fin.sum_univ_succ]
      have hp : (fun x => ((-a 0 + f x) ^ 2 + (a 0 + f x) ^ 2) / 2) =
          fun x => a 0 ^ 2 + f x ^ 2 := by funext x; ring
      rw [hp, cubeAverage_add, cubeAverage_const, ih'.2.1]
    have h3 : cubeAverage (fun x => (∑ i, a i * boolSign (x i)) ^ 3) = 0 := by
      rw [avg 3]
      have hp : (fun x => ((-a 0 + f x) ^ 3 + (a 0 + f x) ^ 3) / 2) =
          fun x => 3 * a 0 ^ 2 * f x + f x ^ 3 := by funext x; ring
      rw [hp, cubeAverage_add, cubeAverage_const_mul, ih'.1, ih'.2.2.1]
      ring
    refine ⟨hm, h2, h3, ?_⟩
    rw [avg 4, Fin.sum_univ_succ]
    have hp : (fun x => ((-a 0 + f x) ^ 4 + (a 0 + f x) ^ 4) / 2) =
        fun x => a 0 ^ 4 + 6 * a 0 ^ 2 * f x ^ 2 + f x ^ 4 := by funext x; ring
    rw [hp, cubeAverage_add, cubeAverage_add, cubeAverage_const, cubeAverage_const_mul, ih'.2.1]
    have hfour := ih'.2.2.2
    change cubeAverage (fun x => f x ^ 4) ≤ _ at hfour
    change _ ≤ 3 * (a 0 ^ 2 + ∑ i, b i ^ 2) ^ 2
    nlinarith [sq_nonneg (a 0 ^ 2)]

private lemma cube_linear_third_abs {n : ℕ} (a : Fin n → ℝ) (ha : (∑ i, a i ^ 2) = 1) :
    cubeAverage (fun x => |∑ i, a i * boolSign (x i)| ^ 3) ≤ 2 := by
  let f : BooleanCube n → ℝ := fun x => ∑ i, a i * boolSign (x i)
  have hcs := cubeAverage_mul_mul_le (fun x => |f x|) (fun x => f x ^ 2)
  have he : ∀ z : ℝ, |z| * z ^ 2 = |z| ^ 3 := by
    intro z
    rw [← sq_abs]
    ring
  have he' : ∀ z : ℝ, (z ^ 2) ^ 2 = z ^ 4 := by intro z; ring
  simp only [he, sq_abs, he'] at hcs
  have hm := cube_linear_moments n a
  rw [ha] at hm
  have hm2 : cubeAverage (fun x => f x ^ 2) = 1 := hm.2.1
  rw [hm2, one_mul] at hcs
  have hfour := hm.2.2.2
  change cubeAverage (fun x => f x ^ 4) ≤ 3 * 1 ^ 2 at hfour
  change cubeAverage (fun x => |f x| ^ 3) ≤ 2
  nlinarith

private def tripleSign (v : TripleVote) (i : Fin 3) : ℝ := ![boolSign v.1, boolSign v.2.1, boolSign v.2.2] i

private def edgeVector (e : Fin 3) (i : Fin 3) : ℝ :=
  (![![1, -1, 0], ![0, 1, -1], ![-1, 0, 1]] : Fin 3 → Fin 3 → ℝ) e i

private noncomputable def tripleCovariance (μ : TripleVote → ℝ) (i j : Fin 3) : ℝ :=
  tripleExpectation μ (fun v => tripleSign v i * tripleSign v j)

private lemma tripleSign_sq (v : TripleVote) (i : Fin 3) : tripleSign v i ^ 2 = 1 := by
  fin_cases i <;> simp [tripleSign, boolSign_sq]

private lemma tripleCovariance_diag (μ : TripleVote → ℝ) (hsum : (∑ v, μ v) = 1) (i : Fin 3) :
    tripleCovariance μ i i = 1 := by
  unfold tripleCovariance tripleExpectation
  simp only [← pow_two, tripleSign_sq, mul_one, hsum]

private lemma tripleSign_legal_sum (i j : Fin 3) :
    (∑ v : TripleVote, if legalTripleVote v then tripleSign v i * tripleSign v j else 0) =
      if i = j then 6 else -2 := by
  simp only [Fintype.sum_prod_type, Fintype.sum_bool]
  fin_cases i <;> fin_cases j <;>
    norm_num [legalTripleVote, tripleSign, boolSign]

private lemma edgeVector_sum (i j : Fin 3) :
    (∑ e : Fin 3, edgeVector e i * edgeVector e j) = if i = j then 2 else -1 := by
  fin_cases i <;> fin_cases j <;> norm_num [Fin.sum_univ_succ, edgeVector]

private abbrev LatentIndex := TripleVote ⊕ Fin 3

private noncomputable def residualAtom (μ : TripleVote → ℝ) (α : ℝ) (v : TripleVote) : ℝ :=
  μ v - if legalTripleVote v then α else 0

private noncomputable def latentCoefficient (μ : TripleVote → ℝ) (α : ℝ) (i : Fin 3) : LatentIndex → ℝ
  | Sum.inl v => Real.sqrt (residualAtom μ α v / (1 - 2 * α)) * tripleSign v i
  | Sum.inr e => Real.sqrt (2 * α / (1 - 2 * α)) * edgeVector e i

private lemma residualAtom_nonneg (μ : TripleVote → ℝ) (α : ℝ)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v) (v : TripleVote) :
    0 ≤ residualAtom μ α v := by
  unfold residualAtom
  split_ifs with hv
  · exact sub_nonneg.mpr (hmin v hv)
  · simpa using hμ v

private lemma latentCoefficient_inner (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (i j : Fin 3) :
    (∑ l : LatentIndex, latentCoefficient μ α i l * latentCoefficient μ α j l) =
      (tripleCovariance μ i j - if i = j then 2 * α else 0) / (1 - 2 * α) := by
  classical
  have hr : 0 < 1 - 2 * α := by linarith
  have hsq (v : TripleVote) : Real.sqrt (residualAtom μ α v / (1 - 2 * α)) ^ 2 =
      residualAtom μ α v / (1 - 2 * α) :=
    Real.sq_sqrt (div_nonneg (residualAtom_nonneg μ α hμ hmin v) hr.le)
  have hs : Real.sqrt (2 * α / (1 - 2 * α)) ^ 2 = 2 * α / (1 - 2 * α) :=
    Real.sq_sqrt (div_nonneg (by linarith) hr.le)
  rw [Fintype.sum_sum_type]
  have hm (a b c : ℝ) : (a * b) * (a * c) = a ^ 2 * b * c := by ring
  simp only [latentCoefficient, hm, hsq, hs]
  have he : (∑ v : TripleVote, residualAtom μ α v * tripleSign v i * tripleSign v j) =
      tripleCovariance μ i j - α *
        (∑ v : TripleVote, if legalTripleVote v then tripleSign v i * tripleSign v j else 0) := by
    unfold residualAtom tripleCovariance tripleExpectation
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    split_ifs <;> ring
  have hdiv : (∑ v : TripleVote, residualAtom μ α v / (1 - 2 * α) * tripleSign v i * tripleSign v j) =
      (∑ v : TripleVote, residualAtom μ α v * tripleSign v i * tripleSign v j) / (1 - 2 * α) := by
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro v _
    ring
  have hed : (∑ e : Fin 3, (2 * α / (1 - 2 * α)) * edgeVector e i * edgeVector e j) =
      (2 * α / (1 - 2 * α)) * ∑ e : Fin 3, edgeVector e i * edgeVector e j := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hdiv, he, hed, tripleSign_legal_sum, edgeVector_sum]
  by_cases hij : i = j <;> simp only [hij, ite_true, ite_false] <;> ring

private lemma latentCoefficient_norm (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (i : Fin 3) :
    (∑ l : LatentIndex, latentCoefficient μ α i l ^ 2) = 1 := by
  simp only [pow_two]
  rw [latentCoefficient_inner μ α hα hα1 hμ hmin, ite_eq_left rfl, tripleCovariance_diag μ hsum]
  exact div_self (by linarith)

private noncomputable def smoothPenalty (x : ℝ) : ℝ := x ^ 2 * (1 - Real.smoothTransition x)

private lemma smoothPenalty_contDiff : ContDiff ℝ 3 smoothPenalty := by
  unfold smoothPenalty
  exact (contDiff_id.pow 2).mul (contDiff_const.sub Real.smoothTransition.contDiff)

private lemma smoothPenalty_nonneg (x : ℝ) : 0 ≤ smoothPenalty x := by
  exact mul_nonneg (sq_nonneg x) (sub_nonneg.mpr (Real.smoothTransition.le_one x))

private lemma smoothPenalty_of_nonpos (x : ℝ) (hx : x ≤ 0) : smoothPenalty x = x ^ 2 := by
  simp [smoothPenalty, Real.smoothTransition.zero_of_nonpos hx]

private lemma smoothPenalty_of_one_le (x : ℝ) (hx : 1 ≤ x) : smoothPenalty x = 0 := by
  simp [smoothPenalty, Real.smoothTransition.one_of_one_le hx]

private lemma smoothPenalty_le_one_of_nonneg (x : ℝ) (hx : 0 ≤ x) : smoothPenalty x ≤ 1 := by
  by_cases hx1 : x ≤ 1
  · have h1 := Real.smoothTransition.le_one x
    have h0 := Real.smoothTransition.nonneg x
    have h2 : x ^ 2 ≤ 1 := by nlinarith
    unfold smoothPenalty
    nlinarith [mul_nonneg (sq_nonneg x) h0]
  · rw [smoothPenalty_of_one_le x (le_of_not_ge hx1)]
    norm_num

private lemma smoothPenalty_derivative_bounded :
    ∃ B : ℝ, 0 < B ∧ ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B := by
  have hs : Function.support (iteratedDeriv 3 smoothPenalty) ⊆ Set.Icc (0 : ℝ) 1 := by
    intro x hx
    by_contra hn
    have hh : x < 0 ∨ 1 < x := by
      by_cases hx0 : 0 ≤ x
      · exact Or.inr (lt_of_not_ge (fun hx1 => hn ⟨hx0, hx1⟩))
      · exact Or.inl (lt_of_not_ge hx0)
    rcases hh with hx0 | hx1
    · have he : smoothPenalty =ᶠ[nhds x] fun y => y ^ 2 := by
        filter_upwards [IsOpen.eventually_mem isOpen_Iio hx0] with y hy
        exact smoothPenalty_of_nonpos y hy.le
      have hd := he.iteratedDeriv_eq 3
      norm_num [iteratedDeriv_pow, Nat.descFactorial] at hd
      exact hx hd
    · have he : smoothPenalty =ᶠ[nhds x] fun _ => (0 : ℝ) := by
        filter_upwards [IsOpen.eventually_mem (isOpen_Ioi (a := 1)) hx1] with y hy
        exact smoothPenalty_of_one_le y (Set.mem_Ioi.mp hy).le
      have hd := he.iteratedDeriv_eq 3
      exact hx (by simpa using hd)
  have hc : HasCompactSupport (iteratedDeriv 3 smoothPenalty) :=
    IsCompact.of_isClosed_subset isCompact_Icc (isClosed_tsupport _)
      (closure_minimal hs isClosed_Icc)
  have hd : Continuous (iteratedDeriv 3 smoothPenalty) :=
    smoothPenalty_contDiff.continuous_iteratedDeriv 3 (by norm_num)
  obtain ⟨B, hB⟩ := hd.bounded_above_of_compact_support hc
  exact ⟨max 1 B, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
    fun x => (hB x).trans (le_max_right _ _)⟩

private noncomputable def scaledPenalty (γ x : ℝ) : ℝ :=
  γ ^ 2 * (smoothPenalty (x / γ) + smoothPenalty ((1 - x) / γ))

private noncomputable def unitClip (x : ℝ) : ℝ := max 0 (min 1 x)

private lemma unitClip_mem (x : ℝ) : 0 ≤ unitClip x ∧ unitClip x ≤ 1 := by
  constructor
  · exact le_max_left _ _
  · exact max_le (by norm_num) (min_le_left _ _)

private lemma unitClip_of_mem (x : ℝ) (hx : 0 ≤ x ∧ x ≤ 1) : unitClip x = x := by
  rw [unitClip, min_eq_right hx.2, max_eq_right hx.1]

private lemma scaledPenalty_contDiff (γ : ℝ) : ContDiff ℝ 3 (scaledPenalty γ) := by
  unfold scaledPenalty
  apply contDiff_const.mul
  exact (smoothPenalty_contDiff.comp (contDiff_id.div_const γ)).add
    (smoothPenalty_contDiff.comp ((contDiff_const.sub contDiff_id).div_const γ))

private lemma scaledPenalty_clip_bound (γ x : ℝ) (hγ : 0 < γ) :
    (x - unitClip x) ^ 2 ≤ scaledPenalty γ x := by
  unfold scaledPenalty
  have h0 := smoothPenalty_nonneg (x / γ)
  have h1 := smoothPenalty_nonneg ((1 - x) / γ)
  by_cases hx0 : x < 0
  · have hx : x / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg hx0.le hγ.le
    rw [smoothPenalty_of_nonpos _ hx]
    have he : unitClip x = 0 := by simp [unitClip, le_of_lt hx0, min_eq_right (by linarith : x ≤ 1)]
    rw [he, sub_zero, div_pow]
    have hh : γ ^ 2 * (x ^ 2 / γ ^ 2) = x ^ 2 := by field_simp
    nlinarith [mul_nonneg (sq_nonneg γ) h1]
  · by_cases hx1 : 1 < x
    · have hx : (1 - x) / γ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hγ.le
      rw [smoothPenalty_of_nonpos _ hx]
      have he : unitClip x = 1 := by simp [unitClip, min_eq_left hx1.le]
      rw [he, div_pow]
      have hh : γ ^ 2 * ((1 - x) ^ 2 / γ ^ 2) = (1 - x) ^ 2 := by field_simp
      nlinarith [mul_nonneg (sq_nonneg γ) h0]
    · rw [unitClip_of_mem x ⟨le_of_not_gt hx0, le_of_not_gt hx1⟩, sub_self, zero_pow (by omega : (2 : ℕ) ≠ 0)]
      exact mul_nonneg (sq_nonneg γ) (add_nonneg h0 h1)

private lemma scaledPenalty_near_bound (γ x y : ℝ) (hγ : 0 < γ) (hy : 0 ≤ y ∧ y ≤ 1) :
    scaledPenalty γ x ≤ 2 * (x - y) ^ 2 + 2 * γ ^ 2 := by
  have hb (z u : ℝ) (hu : 0 ≤ u) : γ ^ 2 * smoothPenalty (z / γ) ≤ (z - u) ^ 2 + γ ^ 2 := by
    by_cases hz : z ≤ 0
    · rw [smoothPenalty_of_nonpos _ (div_nonpos_of_nonpos_of_nonneg hz hγ.le), div_pow]
      have he : γ ^ 2 * (z ^ 2 / γ ^ 2) = z ^ 2 := by field_simp
      rw [he]
      nlinarith [mul_nonpos_of_nonpos_of_nonneg hz hu, sq_nonneg γ, sq_nonneg u]
    · have hh := smoothPenalty_le_one_of_nonneg (z / γ) (div_nonneg (le_of_not_ge hz) hγ.le)
      have hm := mul_le_mul_of_nonneg_left hh (sq_nonneg γ)
      nlinarith [sq_nonneg (z - u)]
  have h1 := hb x y hy.1
  have h2 := hb (1 - x) (1 - y) (sub_nonneg.mpr hy.2)
  unfold scaledPenalty
  nlinarith

private lemma scaledPenalty_derivative_bound (γ B : ℝ) (hγ : 0 < γ)
    (hB : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B) (x : ℝ) :
    |iteratedDeriv 3 (scaledPenalty γ) x| ≤ 2 * B / γ := by
  have hc : ContDiff ℝ 3 (fun x => smoothPenalty (x / γ)) :=
    smoothPenalty_contDiff.comp (contDiff_id.div_const γ)
  have hd : ContDiff ℝ 3 (fun x => smoothPenalty ((1 - x) / γ)) :=
    smoothPenalty_contDiff.comp ((contDiff_const.sub contDiff_id).div_const γ)
  have he : iteratedDeriv 3 (fun x => smoothPenalty (x / γ)) =
      fun x => (γ⁻¹) ^ 3 * iteratedDeriv 3 smoothPenalty (x / γ) := by
    have h := iteratedDeriv_comp_const_mul smoothPenalty_contDiff γ⁻¹
    simpa only [div_eq_mul_inv, mul_comm γ⁻¹] using h
  have hf : iteratedDeriv 3 (fun x => smoothPenalty ((1 - x) / γ)) x =
      -(γ⁻¹) ^ 3 * iteratedDeriv 3 smoothPenalty ((1 - x) / γ) := by
    have h := congrFun (iteratedDeriv_comp_const_sub (n := 3)
      (f := fun z => smoothPenalty (z / γ)) (s := 1)) x
    rw [he] at h
    norm_num at h
    simpa using h
  unfold scaledPenalty
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_fun_add hc.contDiffAt hd.contDiffAt, he, hf,
    abs_mul, abs_of_nonneg (sq_nonneg γ)]
  have hl := abs_add_le ((γ⁻¹) ^ 3 * iteratedDeriv 3 smoothPenalty (x / γ))
    (-(γ⁻¹) ^ 3 * iteratedDeriv 3 smoothPenalty ((1 - x) / γ))
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hγ.le) _)] at hl
  have hm : 0 ≤ (γ⁻¹) ^ 3 := pow_nonneg (inv_nonneg.mpr hγ.le) _
  have hb1 := mul_le_mul_of_nonneg_left (hB (x / γ)) hm
  have hb2 := mul_le_mul_of_nonneg_left (hB ((1 - x) / γ)) hm
  have hh := mul_le_mul_of_nonneg_left (hl.trans (add_le_add hb1 hb2)) (sq_nonneg γ)
  convert hh using 1
  field_simp
  ring

private noncomputable def truncateCoefficient {n : ℕ} (d : ℕ) (c : Finset (Fin n) → ℝ)
    (S : Finset (Fin n)) : ℝ := if S.card ≤ d then c S else 0

private lemma truncateCoefficient_degree {n : ℕ} (c : Finset (Fin n) → ℝ) (d : ℕ) :
    ∀ S, d < S.card → truncateCoefficient d c S = 0 := by
  intro S hS
  simp [truncateCoefficient, not_le_of_gt hS]

private lemma truncateCoefficient_influence {n : ℕ} (c : Finset (Fin n) → ℝ) (d : ℕ) (i : Fin n) :
    coefficientInfluence (truncateCoefficient d c) i ≤ coefficientInfluence c i := by
  classical
  apply Finset.sum_le_sum
  intro S _
  unfold truncateCoefficient
  by_cases hi : i ∈ S <;> by_cases hd : S.card ≤ d <;> simp [hi, hd, sq_nonneg]

private lemma truncateCoefficient_energy {n : ℕ} (c : Finset (Fin n) → ℝ) (d : ℕ) :
    coefficientEnergy (truncateCoefficient d c) ≤ coefficientEnergy c := by
  classical
  apply Finset.sum_le_sum
  intro S _
  unfold truncateCoefficient
  by_cases hd : S.card ≤ d <;> simp [hd, sq_nonneg]

private lemma tensor_multilinear_difference_energy {A : Type*} [Fintype A] {n : ℕ}
    (μ X : Fin n → A → ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (c d : Finset (Fin n) → ℝ) :
    tensorAverage μ (fun x => (multilinearEval c (fun i => X i (x i)) -
      multilinearEval d (fun i => X i (x i))) ^ 2) = coefficientEnergy (fun S => c S - d S) := by
  have he (z : Fin n → ℝ) : multilinearEval c z - multilinearEval d z =
      multilinearEval (fun S => c S - d S) z := by
    unfold multilinearEval
    simp [sub_mul, Finset.sum_sub_distrib]
  simp only [he, pow_two]
  simpa only [coefficientEnergy, pow_two] using
    tensor_multilinear_parseval μ X hsum hmean hsecond (fun S => c S - d S) (fun S => c S - d S)

private lemma noise_truncation_energy {n : ℕ} (c : Finset (Fin n) → ℝ) (d : ℕ) (t : ℝ)
    (ht : |t| ≤ 1) :
    coefficientEnergy (fun S => t ^ S.card * c S - truncateCoefficient d (fun S => t ^ S.card * c S) S) ≤
      (t ^ d) ^ 2 * coefficientEnergy c := by
  classical
  unfold coefficientEnergy
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro S _
  by_cases hd : S.card ≤ d
  · simp [truncateCoefficient, hd, mul_nonneg (sq_nonneg (t ^ d)) (sq_nonneg (c S))]
  · simp only [truncateCoefficient, hd, ite_false, sub_zero, mul_pow]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    have h := pow_le_pow_of_le_one (abs_nonneg t) ht (le_of_not_ge hd)
    have hh := pow_le_pow_left₀ (pow_nonneg (abs_nonneg _) _) h 2
    have ha : |t| ^ S.card = |t ^ S.card| := (abs_pow _ _).symm
    have hb : |t| ^ d = |t ^ d| := (abs_pow _ _).symm
    rw [ha, hb, sq_abs, sq_abs] at hh
    exact hh

private lemma finite_clipping_from_invariance {A : Type*} [Fintype A] {n : ℕ}
    (μ ν X : Fin n → A → ℝ)
    (hμ : ∀ i a, 0 ≤ μ i a) (hν : ∀ i a, 0 ≤ ν i a)
    (hsumμ : ∀ i, (∑ a, μ i a) = 1) (hsumν : ∀ i, (∑ a, ν i a) = 1)
    (hmeanμ : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecondμ : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (hthirdμ : ∀ i, (∑ a, μ i a * X i a ^ 3) = 0)
    (hfourthμ : ∀ i, (∑ a, μ i a * X i a ^ 4) ≤ 3)
    (hmeanν : ∀ i, (∑ a, ν i a * X i a) = 0)
    (hsecondν : ∀ i, (∑ a, ν i a * X i a ^ 2) = 1)
    (hthirdν : ∀ i, (∑ a, ν i a * X i a ^ 3) = 0)
    (hfourthν : ∀ i, (∑ a, ν i a * X i a ^ 4) ≤ 3)
    (habsμ : ∀ i, (∑ a, μ i a * |X i a| ^ 3) ≤ 2)
    (habsν : ∀ i, (∑ a, ν i a * |X i a| ^ 3) ≤ 2)
    (c : Finset (Fin n) → ℝ) (d : ℕ) (τ t γ B : ℝ)
    (hτ : ∀ i, coefficientInfluence c i ≤ τ)
    (ht : |t| ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B)
    (hunit : ∀ x : Fin n → A, (∀ i, μ i (x i) ≠ 0) →
      0 ≤ multilinearEval (fun S => t ^ S.card * c S) (fun i => X i (x i)) ∧
      multilinearEval (fun S => t ^ S.card * c S) (fun i => X i (x i)) ≤ 1) :
    tensorAverage ν (fun x =>
      (multilinearEval (truncateCoefficient d (fun S => t ^ S.card * c S)) (fun i => X i (x i)) -
        unitClip (multilinearEval (truncateCoefficient d (fun S => t ^ S.card * c S)) (fun i => X i (x i)))) ^ 2) ≤
      2 * (t ^ d) ^ 2 * coefficientEnergy c + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * coefficientEnergy c * Real.sqrt τ := by
  classical
  let q := truncateCoefficient d (fun S => t ^ S.card * c S)
  let P : (Fin n → A) → ℝ := fun x => multilinearEval q (fun i => X i (x i))
  let Q : (Fin n → A) → ℝ := fun x => multilinearEval (fun S => t ^ S.card * c S) (fun i => X i (x i))
  have hτq : ∀ i, coefficientInfluence q i ≤ τ := by
    intro i
    apply (truncateCoefficient_influence _ _ _).trans
    apply le_trans _ (hτ i)
    unfold coefficientInfluence
    apply Finset.sum_le_sum
    intro S _
    by_cases hi : i ∈ S
    · simp only [hi, ite_true, mul_pow]
      have hp : (t ^ S.card) ^ 2 ≤ 1 := by
        rw [← sq_abs, abs_pow]
        exact pow_le_one₀ (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) ht)
      exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (one_mul _)
    · simp [hi]
  have hEq : coefficientEnergy q ≤ coefficientEnergy c := by
    apply (truncateCoefficient_energy _ _).trans
    apply Finset.sum_le_sum
    intro S _
    rw [mul_pow]
    have hp : (t ^ S.card) ^ 2 ≤ 1 := by
      rw [← sq_abs, abs_pow]
      exact pow_le_one₀ (pow_nonneg (abs_nonneg _) _) (pow_le_one₀ (abs_nonneg _) ht)
    exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (one_mul _)
  have hinv := finite_invariance_bound μ ν X hμ hν hsumμ hsumν hmeanμ hsecondμ hthirdμ hfourthμ
    hmeanν hsecondν hthirdν hfourthν habsμ habsν (scaledPenalty γ) (scaledPenalty_contDiff γ)
    (2 * B / γ) (by positivity) (scaledPenalty_derivative_bound γ B hγ hderiv)
    q d (truncateCoefficient_degree _ _) τ hτq
  change |tensorAverage μ (fun x => scaledPenalty γ (P x)) -
    tensorAverage ν (fun x => scaledPenalty γ (P x))| ≤ _ at hinv
  have herr : tensorAverage μ (fun x => (P x - Q x) ^ 2) ≤ (t ^ d) ^ 2 * coefficientEnergy c := by
    have he : (fun x => (P x - Q x) ^ 2) = fun x => (Q x - P x) ^ 2 := by funext x; ring
    rw [he]
    dsimp only [P, Q]
    rw [tensor_multilinear_difference_energy μ X hsumμ hmeanμ hsecondμ]
    exact noise_truncation_energy c d t ht
  have hpen : tensorAverage μ (fun x => scaledPenalty γ (P x)) ≤
      2 * (t ^ d) ^ 2 * coefficientEnergy c + 2 * γ ^ 2 := by
    have hh := tensorAverage_mono_on_support μ hμ _ _
      (fun x hx => scaledPenalty_near_bound γ (P x) (Q x) hγ (hunit x hx))
    rw [tensorAverage_add, tensorAverage_const_mul, tensorAverage_const μ hsumμ] at hh
    nlinarith only [hh, herr]
  have hclip := tensorAverage_mono ν hν _ _ (fun x => scaledPenalty_clip_bound γ (P x) hγ)
  have hEs : (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * coefficientEnergy q * Real.sqrt τ ≤
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * coefficientEnergy c * Real.sqrt τ := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    apply mul_le_mul_of_nonneg_left hEq
    positivity
  change tensorAverage ν (fun x => (P x - unitClip (P x)) ^ 2) ≤ _
  have hh := neg_le_of_abs_le (hinv.trans hEs)
  linarith

private lemma tensorAverage_pushforward {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C] {n : ℕ}
    (μ : Fin n → A → ℝ) (ν : Fin n → C → ℝ) (T : Fin n → A → C)
    (hν : ∀ i b, (∑ a, if T i a = b then μ i a else 0) = ν i b)
    (f : (Fin n → C) → ℝ) :
    tensorAverage μ (fun x => f (fun i => T i (x i))) = tensorAverage ν f := by
  classical
  unfold tensorAverage
  calc
    _ = ∑ x : Fin n → A, ∑ y : Fin n → C,
        (∏ i : Fin n, if T i (x i) = y i then μ i (x i) else 0) * f y := by
      apply Finset.sum_congr rfl
      intro x _
      have he (y : Fin n → C) :
          (∏ i : Fin n, if T i (x i) = y i then μ i (x i) else 0) =
            if (fun i => T i (x i)) = y then ∏ i : Fin n, μ i (x i) else 0 := by
        by_cases hxy : (fun i => T i (x i)) = y
        · simp [funext_iff.mp hxy]
        · rw [ite_eq_right hxy]
          obtain ⟨i, hi⟩ : ∃ i, T i (x i) ≠ y i := by
            by_contra hn
            exact hxy (funext (fun i => not_not.mp (not_exists.mp hn i)))
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp only [he, ite_mul, zero_mul]
      simp
    _ = ∑ y : Fin n → C,
        (∑ x : Fin n → A, ∏ i : Fin n, if T i (x i) = y i then μ i (x i) else 0) * f y := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      rw [← Fintype.prod_sum (fun (i : Fin n) (a : A) => if T i a = y i then μ i a else 0)]
      rw [show (fun i : Fin n => ∑ a, if T i a = y i then μ i a else 0) =
        (fun i : Fin n => ν i (y i)) by funext i; exact hν i (y i)]

private lemma tensorAverage_equiv {A C : Type*} [Fintype A] [Fintype C] {n : ℕ}
    (μ : Fin n → A → ℝ) (e : A ≃ C) (f : (Fin n → C) → ℝ) :
    tensorAverage μ (fun x => f (fun i => e (x i))) =
      tensorAverage (fun i b => μ i (e.symm b)) f := by
  classical
  apply tensorAverage_pushforward
  intro i b
  rw [← Equiv.sum_comp e.symm]
  simp

private lemma tensorAverage_sum_inr {A C : Type*} [Fintype A] [Fintype C] {n : ℕ}
    (ν : Fin n → C → ℝ) (f : (Fin n → A ⊕ C) → ℝ) :
    tensorAverage (fun i => Sum.elim (fun _ : A => 0) (ν i)) f =
      tensorAverage ν (fun x => f (fun i => Sum.inr (x i))) := by
  classical
  induction n with
  | zero =>
    simp only [tensorAverage, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [tensorAverage_succ, tensorAverage_succ, ih]
    congr 1
    funext x
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, zero_add]
    apply Finset.sum_congr rfl
    intro a _
    congr 2
    funext i
    exact Fin.cases rfl (fun j => rfl) i

private lemma cubeAverage_tensor {n : ℕ} (f : BooleanCube n → ℝ) :
    cubeAverage f = tensorAverage (fun _ : Fin n => fun _ : Bool => (1 / 2 : ℝ)) f := by
  unfold cubeAverage tensorAverage
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Finset.mul_sum]
  simp [div_eq_mul_inv, mul_comm]

private lemma boolean_sign_moments :
    (∑ b : Bool, (1 / 2 : ℝ) * boolSign b) = 0 ∧
    (∑ b : Bool, (1 / 2 : ℝ) * boolSign b ^ 2) = 1 ∧
    (∑ b : Bool, (1 / 2 : ℝ) * boolSign b ^ 3) = 0 ∧
    (∑ b : Bool, (1 / 2 : ℝ) * boolSign b ^ 4) ≤ 3 ∧
    (∑ b : Bool, (1 / 2 : ℝ) * |boolSign b| ^ 3) ≤ 2 := by
  norm_num [Fintype.sum_bool, boolSign]

private lemma walshCoefficient_energy {n : ℕ} (f : BooleanCube n → ℝ) :
    coefficientEnergy (walshCoefficient f) = cubeAverage (fun x => f x ^ 2) :=
  (walsh_parseval_sq f).symm

private lemma walshCoefficient_empty {n : ℕ} (f : BooleanCube n → ℝ) :
    walshCoefficient f ∅ = cubeAverage f := by
  simp [walshCoefficient_as_average, walshCharacter, _root_.BooleanCube.cubeChi]

private lemma walshCoefficient_influence {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n) :
    coefficientInfluence (walshCoefficient f) i = cubeInfluence f i :=
  (cubeInfluence_fourier f i).symm

private lemma clipping_for_finite_model {A : Type*} [Fintype A] {n : ℕ}
    (ν X : Fin n → A → ℝ)
    (hν : ∀ i a, 0 ≤ ν i a) (hsum : ∀ i, (∑ a, ν i a) = 1)
    (hmean : ∀ i, (∑ a, ν i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, ν i a * X i a ^ 2) = 1)
    (hthird : ∀ i, (∑ a, ν i a * X i a ^ 3) = 0)
    (hfourth : ∀ i, (∑ a, ν i a * X i a ^ 4) ≤ 3)
    (habs : ∀ i, (∑ a, ν i a * |X i a| ^ 3) ≤ 2)
    (f : BooleanCube n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (d : ℕ) (τ t γ B : ℝ) (hτ : ∀ i, cubeInfluence f i ≤ τ)
    (ht : |t| ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B) :
    tensorAverage ν (fun x =>
      (multilinearEval (truncateCoefficient d (fun S => t ^ S.card * walshCoefficient f S))
          (fun i => X i (x i)) -
        unitClip (multilinearEval (truncateCoefficient d (fun S => t ^ S.card * walshCoefficient f S))
          (fun i => X i (x i)))) ^ 2) ≤
      2 * (t ^ d) ^ 2 * cubeAverage (fun x => f x ^ 2) + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * cubeAverage (fun x => f x ^ 2) * Real.sqrt τ := by
  classical
  let u : Fin n → Bool ⊕ A → ℝ := fun _ => Sum.elim (fun _ => 1 / 2) (fun _ => 0)
  let v : Fin n → Bool ⊕ A → ℝ := fun i => Sum.elim (fun _ => 0) (ν i)
  let Y : Fin n → Bool ⊕ A → ℝ := fun i => Sum.elim boolSign (X i)
  have hu : ∀ i a, 0 ≤ u i a := by intro i a; cases a <;> norm_num [u]
  have hv : ∀ i a, 0 ≤ v i a := by
    intro i a
    cases a with
    | inl b => exact le_rfl
    | inr a => exact hν i a
  have hsu : ∀ i, (∑ a, u i a) = 1 := by intro i; norm_num [u, Fintype.sum_sum_type]
  have hsv : ∀ i, (∑ a, v i a) = 1 := by intro i; simp [v, Fintype.sum_sum_type, hsum]
  have hu1 : ∀ i, (∑ a, u i a * Y i a) = 0 := by
    intro i
    simp [u, Y, Fintype.sum_sum_type]
  have hu2 : ∀ i, (∑ a, u i a * Y i a ^ 2) = 1 := by
    intro i
    simpa [u, Y, Fintype.sum_sum_type] using boolean_sign_moments.2.1
  have hu3 : ∀ i, (∑ a, u i a * Y i a ^ 3) = 0 := by
    intro i
    simpa [u, Y, Fintype.sum_sum_type] using boolean_sign_moments.2.2.1
  have hu4 : ∀ i, (∑ a, u i a * Y i a ^ 4) ≤ 3 := by
    intro i
    simpa [u, Y, Fintype.sum_sum_type] using boolean_sign_moments.2.2.2.1
  have huabs : ∀ i, (∑ a, u i a * |Y i a| ^ 3) ≤ 2 := by
    intro i
    simp [u, Y, Fintype.sum_sum_type]
  have hv1 : ∀ i, (∑ a, v i a * Y i a) = 0 := by
    intro i
    simpa [v, Y, Fintype.sum_sum_type] using hmean i
  have hv2 : ∀ i, (∑ a, v i a * Y i a ^ 2) = 1 := by
    intro i
    simpa [v, Y, Fintype.sum_sum_type] using hsecond i
  have hv3 : ∀ i, (∑ a, v i a * Y i a ^ 3) = 0 := by
    intro i
    simpa [v, Y, Fintype.sum_sum_type] using hthird i
  have hv4 : ∀ i, (∑ a, v i a * Y i a ^ 4) ≤ 3 := by
    intro i
    simpa [v, Y, Fintype.sum_sum_type] using hfourth i
  have hvabs : ∀ i, (∑ a, v i a * |Y i a| ^ 3) ≤ 2 := by
    intro i
    simpa [v, Y, Fintype.sum_sum_type] using habs i
  have hunit : ∀ x : Fin n → Bool ⊕ A, (∀ i, u i (x i) ≠ 0) →
      0 ≤ multilinearEval (fun S => t ^ S.card * walshCoefficient f S) (fun i => Y i (x i)) ∧
      multilinearEval (fun S => t ^ S.card * walshCoefficient f S) (fun i => Y i (x i)) ≤ 1 := by
    intro x hx
    let b : BooleanCube n := fun i => Sum.elim id (fun _ => false) (x i)
    have he : (fun i => Y i (x i)) = fun i => boolSign (b i) := by
      funext i
      cases ha : x i with
      | inl a => simp [Y, b, ha]
      | inr a => exact False.elim (hx i (by simp [u, ha]))
    rw [he]
    simpa only [cubeNoise_spectral, multilinearEval, walshCharacter, _root_.BooleanCube.cubeChi] using
      cubeNoise_mem_unit_interval t ht f hf b
  have h := finite_clipping_from_invariance u v Y hu hv hsu hsv hu1 hu2 hu3 hu4
    hv1 hv2 hv3 hv4 huabs hvabs (walshCoefficient f) d τ t γ B
    (by simpa only [walshCoefficient_influence] using hτ) ht hγ hB hderiv hunit
  rw [walshCoefficient_energy] at h
  dsimp only [v] at h
  rw [tensorAverage_sum_inr] at h
  exact h

private lemma cubeAverage_unit_sq_le_one {n : ℕ} (f : BooleanCube n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) : cubeAverage (fun x => f x ^ 2) ≤ 1 := by
  rw [← cubeAverage_const (n := n) (1 : ℝ)]
  apply cubeAverage_mono
  intro x
  rcases hf x with ⟨h0, h1⟩
  nlinarith

private lemma clipping_for_finite_model_simple {A : Type*} [Fintype A] {n : ℕ}
    (ν X : Fin n → A → ℝ)
    (hν : ∀ i a, 0 ≤ ν i a) (hsum : ∀ i, (∑ a, ν i a) = 1)
    (hmean : ∀ i, (∑ a, ν i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, ν i a * X i a ^ 2) = 1)
    (hthird : ∀ i, (∑ a, ν i a * X i a ^ 3) = 0)
    (hfourth : ∀ i, (∑ a, ν i a * X i a ^ 4) ≤ 3)
    (habs : ∀ i, (∑ a, ν i a * |X i a| ^ 3) ≤ 2)
    (f : BooleanCube n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (d : ℕ) (τ t γ B : ℝ) (hτ : ∀ i, cubeInfluence f i ≤ τ)
    (ht : |t| ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B) :
    tensorAverage ν (fun x =>
      (multilinearEval (truncateCoefficient d (fun S => t ^ S.card * walshCoefficient f S))
          (fun i => X i (x i)) -
        unitClip (multilinearEval (truncateCoefficient d (fun S => t ^ S.card * walshCoefficient f S))
          (fun i => X i (x i)))) ^ 2) ≤
      2 * (t ^ d) ^ 2 + 2 * γ ^ 2 + (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ := by
  apply (clipping_for_finite_model ν X hν hsum hmean hsecond hthird hfourth habs
    f hf d τ t γ B hτ ht hγ hB hderiv).trans
  have hE := cubeAverage_unit_sq_le_one f hf
  have h1 := mul_le_mul_of_nonneg_left hE (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg (t ^ d)))
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hE
    (show 0 ≤ (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) by positivity)) (Real.sqrt_nonneg τ)
  linarith

private lemma geometric_degree_bound (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r < 1) (d : ℕ) :
    (d : ℝ) * r ^ d ≤ 1 / (1 - r) := by
  have haux : ∀ m : ℕ, (m : ℝ) * r ^ m * (1 - r) ≤ 1 - r ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hp : 0 ≤ r ^ m := pow_nonneg hr0 _
      have hr : 0 ≤ 1 - r := sub_nonneg.mpr hr1.le
      have hmul := mul_le_mul_of_nonneg_left ih hr0
      rw [pow_succ, Nat.cast_add_one]
      nlinarith [mul_nonneg hp (sq_nonneg (1 - r))]
  apply (le_div_iff₀ (sub_pos.mpr hr1)).mpr
  exact (haux d).trans (by linarith [pow_nonneg hr0 d])

private lemma one_sub_pow_le_mul (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    1 - t ^ m ≤ (m : ℝ) * (1 - t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Nat.cast_add_one]
    have hh := mul_le_mul_of_nonneg_left ih ht0
    have hn : 0 ≤ (m : ℝ) * (1 - t) * (1 - t) := by positivity
    nlinarith

private lemma noise_multiplier_bound (ρ t : ℝ) (hρ : |ρ| < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (m : ℕ) :
    |ρ ^ m * (1 - (t ^ m) ^ 2)| ≤ 2 * (1 - t) / (1 - |ρ|) := by
  have htp : 0 ≤ t ^ m := pow_nonneg ht0 _
  have htq : t ^ m ≤ 1 := pow_le_one₀ ht0 ht1
  rw [abs_mul, abs_pow, abs_of_nonneg (by nlinarith : 0 ≤ 1 - (t ^ m) ^ 2)]
  have h1 : 1 - (t ^ m) ^ 2 ≤ 2 * (m : ℝ) * (1 - t) := by
    have hb := one_sub_pow_le_mul t ht0 ht1 m
    nlinarith [sq_nonneg (1 - t ^ m)]
  have h2 := mul_le_mul_of_nonneg_left h1 (pow_nonneg (abs_nonneg ρ) m)
  have h3 := mul_le_mul_of_nonneg_right (geometric_degree_bound |ρ| (abs_nonneg _) hρ m)
    (show 0 ≤ 2 * (1 - t) by linarith)
  calc
    _ ≤ |ρ| ^ m * (2 * (m : ℝ) * (1 - t)) := h2
    _ = (m : ℝ) * |ρ| ^ m * (2 * (1 - t)) := by ring
    _ ≤ _ := h3
    _ = _ := by ring

private lemma jointAverage_smoothing_bound {n : ℕ} (ρ t : ℝ) (hρ : |ρ| < 1)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (f g : BooleanCube n → ℝ)
    (hf : cubeAverage (fun x => f x ^ 2) ≤ 1)
    (hg : cubeAverage (fun x => g x ^ 2) ≤ 1) :
    |jointAverage ρ f g - jointAverage ρ (cubeNoise t f) (cubeNoise t g)| ≤
      2 * (1 - t) / (1 - |ρ|) := by
  apply (jointAverage_noise_error ρ t f g).trans
  have hsum : (∑ S, |walshCoefficient f S * walshCoefficient g S|) ≤ 1 := by
    have hc := coefficientEnergy_cauchy (walshCoefficient f) (walshCoefficient g)
    rw [walshCoefficient_energy, walshCoefficient_energy] at hc
    have hs1 : Real.sqrt (cubeAverage (fun x => f x ^ 2)) ≤ 1 := Real.sqrt_le_one.mpr hf
    have hs2 : Real.sqrt (cubeAverage (fun x => g x ^ 2)) ≤ 1 := Real.sqrt_le_one.mpr hg
    exact hc.trans ((mul_le_mul hs1 hs2 (Real.sqrt_nonneg _) (by norm_num)).trans_eq (one_mul _))
  calc
    _ ≤ ∑ S : Finset (Fin n), (2 * (1 - t) / (1 - |ρ|)) *
        |walshCoefficient f S * walshCoefficient g S| := by
      apply Finset.sum_le_sum
      intro S _
      exact mul_le_mul_of_nonneg_right (noise_multiplier_bound ρ t hρ ht0 ht1 S.card) (abs_nonneg _)
    _ = (2 * (1 - t) / (1 - |ρ|)) * (∑ S, |walshCoefficient f S * walshCoefficient g S|) :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by
      have hconst : 0 ≤ 2 * (1 - t) / (1 - |ρ|) :=
        div_nonneg (by linarith) (sub_nonneg.mpr hρ.le)
      simpa using mul_le_mul_of_nonneg_left hsum hconst

private lemma tensorAverage_unit_mean_bound {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (f : (Fin n → A) → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    0 ≤ tensorAverage μ f ∧ tensorAverage μ f ≤ 1 := by
  refine ⟨tensorAverage_nonneg μ hμ f (fun x => (hf x).1), ?_⟩
  have h := tensorAverage_mono μ hμ f (fun _ => 1) (fun x => (hf x).2)
  rwa [tensorAverage_const μ hsum] at h

private lemma tensorAverage_absolute_bound {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hsum : ∀ i, (∑ a, μ i a) = 1) (f : (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => |f x|) ≤ Real.sqrt (tensorAverage μ (fun x => f x ^ 2)) := by
  have hc := tensorAverage_cauchy μ hμ (fun x => |f x|) (fun _ => 1)
  simp only [mul_one, sq_abs, one_pow, tensorAverage_const μ hsum] at hc
  exact Real.le_sqrt_of_sq_le hc

private lemma tensor_clipping_mean_error {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hsum : ∀ i, (∑ a, μ i a) = 1) (f : (Fin n → A) → ℝ) (η : ℝ)
    (hη : tensorAverage μ (fun x => (f x - unitClip (f x)) ^ 2) ≤ η) :
    |tensorAverage μ f - tensorAverage μ (fun x => unitClip (f x))| ≤ Real.sqrt η := by
  rw [← tensorAverage_sub]
  exact (tensorAverage_abs μ hμ _).trans
    ((tensorAverage_absolute_bound μ hμ hsum _).trans (Real.sqrt_le_sqrt hη))

private lemma tensor_clipping_correlation_error {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hsum : ∀ i, (∑ a, μ i a) = 1) (f g : (Fin n → A) → ℝ)
    (_hf2 : tensorAverage μ (fun x => f x ^ 2) ≤ 1)
    (hg2 : tensorAverage μ (fun x => g x ^ 2) ≤ 1) (η : ℝ)
    (hf : tensorAverage μ (fun x => (f x - unitClip (f x)) ^ 2) ≤ η)
    (hg : tensorAverage μ (fun x => (g x - unitClip (g x)) ^ 2) ≤ η) :
    |tensorAverage μ (fun x => f x * g x) -
      tensorAverage μ (fun x => unitClip (f x) * unitClip (g x))| ≤ 2 * Real.sqrt η := by
  have hη0 : 0 ≤ η := (tensorAverage_nonneg μ hμ _ (fun x => sq_nonneg _)).trans hf
  have h1 : |tensorAverage μ (fun x => (f x - unitClip (f x)) * g x)| ≤ Real.sqrt η := by
    have hc := tensorAverage_cauchy μ hμ (fun x => f x - unitClip (f x)) g
    have hm := mul_le_mul hf hg2
      (tensorAverage_nonneg μ hμ _ (fun x => sq_nonneg _)) hη0
    exact Real.abs_le_sqrt (hc.trans (by simpa using hm))
  have hu : tensorAverage μ (fun x => unitClip (f x) ^ 2) ≤ 1 := by
    have h := tensorAverage_mono μ hμ (fun x => unitClip (f x) ^ 2) (fun _ => 1) (fun x => by
      rcases unitClip_mem (f x) with ⟨h0, h1⟩
      nlinarith)
    rwa [tensorAverage_const μ hsum] at h
  have h2 : |tensorAverage μ (fun x => unitClip (f x) * (g x - unitClip (g x)))| ≤ Real.sqrt η := by
    have hc := tensorAverage_cauchy μ hμ (fun x => unitClip (f x)) (fun x => g x - unitClip (g x))
    have hm := mul_le_mul hu hg
      (tensorAverage_nonneg μ hμ _ (fun x => sq_nonneg _)) (by norm_num : (0 : ℝ) ≤ 1)
    exact Real.abs_le_sqrt (hc.trans (by simpa using hm))
  have he : tensorAverage μ (fun x => f x * g x) -
      tensorAverage μ (fun x => unitClip (f x) * unitClip (g x)) =
      tensorAverage μ (fun x => (f x - unitClip (f x)) * g x) +
        tensorAverage μ (fun x => unitClip (f x) * (g x - unitClip (g x))) := by
    rw [← tensorAverage_sub, ← tensorAverage_add]
    congr 1
    funext x
    ring
  rw [he]
  exact (abs_add_le _ _).trans (by linarith)

private lemma reflection_dot {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b c : ι → ℝ) (j : ι) (haj : a j = 0) (ha : (∑ l, a l ^ 2) = 1) :
    (∑ l, (b l - ((∑ l, a l * b l) - b j) * (a l - if l = j then 1 else 0)) *
      (c l - ((∑ l, a l * c l) - c j) * (a l - if l = j then 1 else 0))) =
      ∑ l, b l * c l := by
  let w : ι → ℝ := fun l => a l - if l = j then 1 else 0
  have hw : (∑ l, w l ^ 2) = 2 := by
    have he (l : ι) : w l ^ 2 = a l ^ 2 - 2 * a l * (if l = j then 1 else 0) +
        (if l = j then 1 else 0) := by
      dsimp [w]
      by_cases hj : l = j
      · simp only [hj, ite_true]
        ring
      · simp [hj]
    simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ha]
    norm_num [haj]
  have hwb : (∑ l, b l * w l) = (∑ l, a l * b l) - b j := by
    dsimp [w]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hwc : (∑ l, c l * w l) = (∑ l, a l * c l) - c j := by
    dsimp [w]
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    congr 1
    apply Finset.sum_congr rfl
    intro l _
    ring
  change (∑ l, (b l - ((∑ l, a l * b l) - b j) * w l) *
    (c l - ((∑ l, a l * c l) - c j) * w l)) = _
  have he (l : ι) : (b l - ((∑ l, a l * b l) - b j) * w l) *
      (c l - ((∑ l, a l * c l) - c j) * w l) =
        b l * c l - ((∑ l, a l * c l) - c j) * (b l * w l) -
        ((∑ l, a l * b l) - b j) * (c l * w l) +
        (((∑ l, a l * b l) - b j) * ((∑ l, a l * c l) - c j)) * w l ^ 2 := by ring
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hw, hwb, hwc]
  ring

private noncomputable def alignedCoefficient (μ : TripleVote → ℝ) (α : ℝ)
    (i : Fin 3) (l : LatentIndex) : ℝ :=
  latentCoefficient μ α i l -
    ((∑ l : LatentIndex, latentCoefficient μ α 0 l * latentCoefficient μ α i l) -
      latentCoefficient μ α i (Sum.inr 1)) *
    (latentCoefficient μ α 0 l - if l = Sum.inr 1 then 1 else 0)

private lemma latentCoefficient_zero_edge (μ : TripleVote → ℝ) (α : ℝ) :
    latentCoefficient μ α 0 (Sum.inr 1) = 0 := by
  simp [latentCoefficient, edgeVector]

private lemma alignedCoefficient_first (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (l : LatentIndex) :
    alignedCoefficient μ α 0 l = if l = Sum.inr 1 then 1 else 0 := by
  unfold alignedCoefficient
  have h := latentCoefficient_norm μ α hα hα1 hμ hmin hsum 0
  simp only [pow_two] at h
  rw [h, latentCoefficient_zero_edge]
  ring

private lemma alignedCoefficient_inner (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (i j : Fin 3) :
    (∑ l : LatentIndex, alignedCoefficient μ α i l * alignedCoefficient μ α j l) =
      (tripleCovariance μ i j - if i = j then 2 * α else 0) / (1 - 2 * α) := by
  unfold alignedCoefficient
  rw [reflection_dot (latentCoefficient μ α 0) (latentCoefficient μ α i)
    (latentCoefficient μ α j) (Sum.inr 1) (latentCoefficient_zero_edge μ α)
    (latentCoefficient_norm μ α hα hα1 hμ hmin hsum 0)]
  exact latentCoefficient_inner μ α hα hα1 hμ hmin i j

private lemma alignedCoefficient_norm (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (i : Fin 3) :
    (∑ l : LatentIndex, alignedCoefficient μ α i l ^ 2) = 1 := by
  simp only [pow_two]
  rw [alignedCoefficient_inner μ α hα hα1 hμ hmin hsum, ite_eq_left rfl,
    tripleCovariance_diag μ hsum]
  exact div_self (by linarith)

private lemma reverse_tensorization {A J : Type*} [Fintype A] [Fintype J]
    (u : A → ℝ) (μ : J → ℝ) (p q r : J → A) (M : ℕ)
    (hu : ∀ a, 0 ≤ u a) (hμ : ∀ v, 0 ≤ μ v)
    (hbase : ∀ (f g h : A → ℝ), (∀ a, 0 ≤ f a) → (∀ a, 0 ≤ g a) → (∀ a, 0 ≤ h a) →
      (∑ a, u a * f a) ^ M * (∑ a, u a * g a) ^ M * (∑ a, u a * h a) ^ M ≤
        ∑ v, μ v * f (p v) ^ M * g (q v) ^ M * h (r v) ^ M)
    (n : ℕ) (f g h : (Fin n → A) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x) :
    tensorAverage (fun _ => u) f ^ M * tensorAverage (fun _ => u) g ^ M *
      tensorAverage (fun _ => u) h ^ M ≤ tensorAverage (fun _ => μ)
        (fun x : Fin n → J => f (fun i => p (x i)) ^ M * g (fun i => q (x i)) ^ M *
          h (fun i => r (x i)) ^ M) := by
  classical
  induction n with
  | zero =>
    have hfc : f = fun _ => f default := funext (fun x => congrArg f (Subsingleton.elim _ _))
    have hgc : g = fun _ => g default := funext (fun x => congrArg g (Subsingleton.elim _ _))
    have hhc : h = fun _ => h default := funext (fun x => congrArg h (Subsingleton.elim _ _))
    rw [hfc, hgc, hhc]
    simp only [tensorAverage, Finset.univ_eq_empty, Finset.prod_empty, one_mul, Fintype.sum_unique]
    exact le_rfl
  | succ n ih =>
    let f' : (Fin n → A) → ℝ := fun x => ∑ a, u a * f (Fin.cons a x)
    let g' : (Fin n → A) → ℝ := fun x => ∑ a, u a * g (Fin.cons a x)
    let h' : (Fin n → A) → ℝ := fun x => ∑ a, u a * h (Fin.cons a x)
    have hf' : ∀ x, 0 ≤ f' x := fun x => Finset.sum_nonneg (fun a _ => mul_nonneg (hu a) (hf _))
    have hg' : ∀ x, 0 ≤ g' x := fun x => Finset.sum_nonneg (fun a _ => mul_nonneg (hu a) (hg _))
    have hh' : ∀ x, 0 ≤ h' x := fun x => Finset.sum_nonneg (fun a _ => mul_nonneg (hu a) (hh _))
    rw [tensorAverage_succ (f := f), tensorAverage_succ (f := g), tensorAverage_succ (f := h)]
    apply (ih f' g' h' hf' hg' hh').trans
    rw [tensorAverage_succ]
    apply tensorAverage_mono _ (fun _ => hμ)
    intro x
    have hb := hbase
      (fun a => f (Fin.cons a (fun i => p (x i))))
      (fun a => g (Fin.cons a (fun i => q (x i))))
      (fun a => h (Fin.cons a (fun i => r (x i))))
      (fun a => hf _) (fun a => hg _) (fun a => hh _)
    convert hb using 1
    apply Finset.sum_congr rfl
    intro v _
    have hproj (p : J → A) :
        (fun i : Fin (n + 1) => p ((Fin.cons v x : Fin (n + 1) → J) i)) =
          Fin.cons (p v) (fun i => p (x i)) := by
      funext i
      exact Fin.cases rfl (fun j => rfl) i
    rw [hproj p, hproj q, hproj r]
    ring

private noncomputable def finiteAverage {A : Type*} [Fintype A] (f : A → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card A

private lemma finiteAverage_equiv {A C : Type*} [Fintype A] [Fintype C] (e : A ≃ C) (f : C → ℝ) :
    finiteAverage (fun a => f (e a)) = finiteAverage f := by
  unfold finiteAverage
  rw [Equiv.sum_comp, Fintype.card_congr e]

private lemma finiteAverage_const {A : Type*} [Fintype A] [Nonempty A] (c : ℝ) :
    finiteAverage (fun _ : A => c) = c := by
  unfold finiteAverage
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hc : (Fintype.card A : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  exact mul_div_cancel_left₀ c hc

private lemma finiteAverage_linear_moments {ι : Type*} [Fintype ι] [DecidableEq ι] (a : ι → ℝ)
    (ha : (∑ i, a i ^ 2) = 1) :
    finiteAverage (fun x : ι → Bool => ∑ i, a i * boolSign (x i)) = 0 ∧
    finiteAverage (fun x : ι → Bool => (∑ i, a i * boolSign (x i)) ^ 2) = 1 ∧
    finiteAverage (fun x : ι → Bool => (∑ i, a i * boolSign (x i)) ^ 3) = 0 ∧
    finiteAverage (fun x : ι → Bool => (∑ i, a i * boolSign (x i)) ^ 4) ≤ 3 ∧
    finiteAverage (fun x : ι → Bool => |∑ i, a i * boolSign (x i)| ^ 3) ≤ 2 := by
  classical
  let e := Fintype.equivFin ι
  let E : (Fin (Fintype.card ι) → Bool) ≃ (ι → Bool) := Equiv.arrowCongr e.symm (Equiv.refl Bool)
  let b : Fin (Fintype.card ι) → ℝ := fun i => a (e.symm i)
  have hb : (∑ i, b i ^ 2) = 1 := by
    dsimp [b]
    rw [Equiv.sum_comp e.symm (fun i => a i ^ 2)]
    exact ha
  have he (x : Fin (Fintype.card ι) → Bool) :
      (∑ i, a i * boolSign (E x i)) = ∑ i, b i * boolSign (x i) := by
    rw [← Equiv.sum_comp e.symm]
    apply Finset.sum_congr rfl
    intro i _
    simp [E, b, Equiv.arrowCongr]
  have h1 := cube_linear_moments (Fintype.card ι) b
  have h2 := cube_linear_third_abs b hb
  rw [hb] at h1
  have hchange (F : ℝ → ℝ) :
      finiteAverage (fun x : ι → Bool => F (∑ i, a i * boolSign (x i))) =
        cubeAverage (fun x => F (∑ i, b i * boolSign (x i))) := by
    rw [← finiteAverage_equiv E]
    simp only [he, finiteAverage, cubeAverage, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hchangeId := hchange id
  simp only [id_eq] at hchangeId
  rw [hchangeId, hchange (fun x => x ^ 2), hchange (fun x => x ^ 3),
    hchange (fun x => x ^ 4), hchange (fun x => |x| ^ 3)]
  exact ⟨h1.1, h1.2.1, h1.2.2.1, by simpa using h1.2.2.2, h2⟩

private noncomputable def signVectorWeight {ι : Type*} [Fintype ι] (_ : ι → Bool) : ℝ :=
  (1 / 2 : ℝ) ^ Fintype.card ι

private lemma finiteAverage_as_weight {ι : Type*} [Fintype ι] [DecidableEq ι] (f : (ι → Bool) → ℝ) :
    finiteAverage f = ∑ x : ι → Bool, signVectorWeight x * f x := by
  unfold finiteAverage signVectorWeight
  rw [← Finset.mul_sum]
  simp [div_eq_mul_inv, mul_comm]

private lemma signVectorWeight_sum {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (∑ x : ι → Bool, signVectorWeight x) = 1 := by
  simpa only [mul_one] using (finiteAverage_as_weight (fun _ : ι → Bool => (1 : ℝ))).symm.trans
    (finiteAverage_const 1)

private lemma signVectorWeight_nonneg {ι : Type*} [Fintype ι] (x : ι → Bool) : 0 ≤ signVectorWeight x := by
  unfold signVectorWeight
  positivity

private def tripleBool (v : TripleVote) (i : Fin 3) : Bool := ![v.1, v.2.1, v.2.2] i

private lemma tripleBool_sign (v : TripleVote) (i : Fin 3) : boolSign (tripleBool v i) = tripleSign v i := by
  fin_cases i <;> rfl

private lemma starBitWeight_sum (r : ℝ) : (∑ v : TripleVote, starBitWeight r v) = 1 := by
  simp [starBitWeight, Fintype.sum_prod_type, boolSign]
  ring

private lemma starBitWeight_marginal (r : ℝ) (i : Fin 3) (b : Bool) :
    (∑ v : TripleVote, if tripleBool v i = b then starBitWeight r v else 0) = 1 / 2 := by
  fin_cases i <;> cases b <;> simp [Fintype.sum_prod_type, tripleBool, starBitWeight, boolSign] <;> ring

private lemma starBitWeight_mean (r : ℝ) (i : Fin 3) :
    (∑ v : TripleVote, starBitWeight r v * tripleSign v i) = 0 := by
  fin_cases i <;> simp [Fintype.sum_prod_type, tripleSign, starBitWeight, boolSign]; ring

private lemma starBitWeight_covariance (r : ℝ) (i j : Fin 3) :
    (∑ v : TripleVote, starBitWeight r v * tripleSign v i * tripleSign v j) =
      if i = j then 1 else r := by
  fin_cases i <;> fin_cases j <;>
    simp [Fintype.sum_prod_type, tripleSign, starBitWeight, boolSign] <;> ring

private noncomputable def starVectorWeight {l : ℕ} (r : ℝ) (v : Fin l → TripleVote) : ℝ :=
  ∏ j, starBitWeight r (v j)

private def vectorProjection {l : ℕ} (i : Fin 3) (x : Fin l → TripleVote) : BooleanCube l :=
  fun j => tripleBool (x j) i

private noncomputable def vectorLinearValue {l : ℕ} (a : Fin l → ℝ) (x : BooleanCube l) : ℝ :=
  ∑ j, a j * boolSign (x j)

private lemma starVectorWeight_nonneg {l : ℕ} (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (x : Fin l → TripleVote) :
    0 ≤ starVectorWeight r x := Finset.prod_nonneg (fun _ _ => starBitWeight_nonneg r hr0 hr1 _)

private lemma starVectorWeight_sum (l : ℕ) (r : ℝ) : (∑ x : Fin l → TripleVote, starVectorWeight r x) = 1 := by
  classical
  unfold starVectorWeight
  rw [← Fintype.prod_sum]
  simp only [starBitWeight_sum, Finset.prod_const_one]

private lemma starVectorWeight_marginal {l : ℕ} (r : ℝ) (i : Fin 3) (f : BooleanCube l → ℝ) :
    (∑ x : Fin l → TripleVote, starVectorWeight r x * f (vectorProjection i x)) = cubeAverage f := by
  change tensorAverage (fun _ : Fin l => starBitWeight r) (fun x => f (fun j => tripleBool (x j) i)) = _
  rw [tensorAverage_pushforward _ (fun _ : Fin l => fun _ : Bool => (1 / 2 : ℝ))
    (fun _ v => tripleBool v i) (fun _ => starBitWeight_marginal r i)]
  exact (cubeAverage_tensor f).symm

private lemma starVectorValue_moments {l : ℕ} (r : ℝ) (i : Fin 3) (a : Fin l → ℝ)
    (ha : (∑ j, a j ^ 2) = 1) :
    (∑ x : Fin l → TripleVote, starVectorWeight r x * vectorLinearValue a (vectorProjection i x)) = 0 ∧
    (∑ x : Fin l → TripleVote, starVectorWeight r x * vectorLinearValue a (vectorProjection i x) ^ 2) = 1 ∧
    (∑ x : Fin l → TripleVote, starVectorWeight r x * vectorLinearValue a (vectorProjection i x) ^ 3) = 0 ∧
    (∑ x : Fin l → TripleVote, starVectorWeight r x * vectorLinearValue a (vectorProjection i x) ^ 4) ≤ 3 ∧
    (∑ x : Fin l → TripleVote, starVectorWeight r x * |vectorLinearValue a (vectorProjection i x)| ^ 3) ≤ 2 := by
  have h := cube_linear_moments l a
  rw [ha] at h
  have habs := cube_linear_third_abs a ha
  have hrewrite (F : ℝ → ℝ) :
      (∑ x : Fin l → TripleVote, starVectorWeight r x * F (vectorLinearValue a (vectorProjection i x))) =
        cubeAverage (fun x => F (vectorLinearValue a x)) :=
    starVectorWeight_marginal r i (fun x => F (vectorLinearValue a x))
  have hrewriteId := hrewrite id
  simp only [id_eq] at hrewriteId
  rw [hrewriteId, hrewrite (fun x => x ^ 2), hrewrite (fun x => x ^ 3), hrewrite (fun x => x ^ 4),
    hrewrite (fun x => |x| ^ 3)]
  exact ⟨h.1, h.2.1, h.2.2.1, by simpa only [vectorLinearValue, one_pow, mul_one] using h.2.2.2, habs⟩

private lemma starVector_reverse_base (l m : ℕ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 - 1 / (2 : ℝ) ^ m) (f g h : BooleanCube l → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x) :
    (∑ x : BooleanCube l, signVectorWeight x * f x) ^ (2 ^ m) *
      (∑ x : BooleanCube l, signVectorWeight x * g x) ^ (2 ^ m) *
      (∑ x : BooleanCube l, signVectorWeight x * h x) ^ (2 ^ m) ≤
        ∑ v : Fin l → TripleVote, starVectorWeight r v * f (vectorProjection 0 v) ^ (2 ^ m) *
          g (vectorProjection 1 v) ^ (2 ^ m) * h (vectorProjection 2 v) ^ (2 ^ m) := by
  have hav (f : BooleanCube l → ℝ) : (∑ x, signVectorWeight x * f x) = cubeAverage f := by
    rw [← finiteAverage_as_weight]
    simp [finiteAverage, cubeAverage, BooleanCube]
  rw [hav, hav, hav]
  have h := star_reverse_product m l r hr0 hr f g h hf hg hh
  unfold tripleProductExpectation at h
  have he0 (x : Fin l → TripleVote) : vectorProjection 0 x = fun i => (x i).1 := rfl
  have he1 (x : Fin l → TripleVote) : vectorProjection 1 x = fun i => (x i).2.1 := rfl
  have he2 (x : Fin l → TripleVote) : vectorProjection 2 x = fun i => (x i).2.2 := rfl
  simpa only [starVectorWeight, he0, he1, he2, mul_assoc] using h

private lemma starVector_reverse_product (l m n : ℕ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 - 1 / (2 : ℝ) ^ m)
    (f g h : (Fin n → BooleanCube l) → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x) :
    tensorAverage (fun _ : Fin n => signVectorWeight) f ^ (2 ^ m) *
      tensorAverage (fun _ : Fin n => signVectorWeight) g ^ (2 ^ m) *
      tensorAverage (fun _ : Fin n => signVectorWeight) h ^ (2 ^ m) ≤
        tensorAverage (fun _ : Fin n => starVectorWeight r) (fun x : Fin n → Fin l → TripleVote =>
          f (fun i => vectorProjection 0 (x i)) ^ (2 ^ m) *
          g (fun i => vectorProjection 1 (x i)) ^ (2 ^ m) *
          h (fun i => vectorProjection 2 (x i)) ^ (2 ^ m)) := by
  have hr1 : r ≤ 1 := by
    have hp : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    linarith
  exact reverse_tensorization signVectorWeight (starVectorWeight r)
    (vectorProjection 0) (vectorProjection 1) (vectorProjection 2) (2 ^ m)
    signVectorWeight_nonneg (starVectorWeight_nonneg r hr0 hr1)
    (starVector_reverse_base l m r hr0 hr) n f g h hf hg hh

private lemma starVector_reverse_unit_product (l m n : ℕ) (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 - 1 / (2 : ℝ) ^ m)
    (f g h : (Fin n → BooleanCube l) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    tensorAverage (fun _ : Fin n => signVectorWeight) f ^ (2 ^ m) *
      tensorAverage (fun _ : Fin n => signVectorWeight) g ^ (2 ^ m) *
      tensorAverage (fun _ : Fin n => signVectorWeight) h ^ (2 ^ m) ≤
        tensorAverage (fun _ : Fin n => starVectorWeight r) (fun x : Fin n → Fin l → TripleVote =>
          f (fun i => vectorProjection 0 (x i)) *
          g (fun i => vectorProjection 1 (x i)) *
          h (fun i => vectorProjection 2 (x i))) := by
  have hr1 : r ≤ 1 := by
    have hp : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    linarith
  apply (starVector_reverse_product l m n r hr0 hr f g h (fun x => (hf x).1)
    (fun x => (hg x).1) (fun x => (hh x).1)).trans
  apply tensorAverage_mono _ (fun _ => starVectorWeight_nonneg r hr0 hr1)
  intro x
  have hp (a : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) : a ^ (2 ^ m) ≤ a := by
    simpa only [pow_one] using pow_le_pow_of_le_one ha.1 ha.2
      (show 1 ≤ 2 ^ m from Nat.one_le_pow _ _ (by norm_num))
  exact mul_le_mul (mul_le_mul (hp _ (hf _)) (hp _ (hg _))
    (pow_nonneg (hg _).1 _) (hf _).1) (hp _ (hh _))
    (pow_nonneg (hh _).1 _) (mul_nonneg (hf _).1 (hg _).1)

private lemma tensor_mixed_monomial_inner {A : Type*} [Fintype A] {n : ℕ}
    (μ X Y : Fin n → A → ℝ) (ρ : ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hX : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hY : ∀ i, (∑ a, μ i a * Y i a) = 0)
    (hXY : ∀ i, (∑ a, μ i a * X i a * Y i a) = ρ)
    (S T : Finset (Fin n)) :
    tensorAverage μ (fun x => (∏ i ∈ S, X i (x i)) * (∏ i ∈ T, Y i (x i))) =
      if S = T then ρ ^ S.card else 0 := by
  classical
  have he : (fun x : Fin n → A => (∏ i ∈ S, X i (x i)) * (∏ i ∈ T, Y i (x i))) =
      (fun x : Fin n → A => ∏ i : Fin n,
        (if i ∈ S then X i (x i) else 1) * (if i ∈ T then Y i (x i) else 1)) := by
    funext x
    rw [Finset.prod_mul_distrib]
    simp
  rw [he, tensorAverage_prod μ (fun (i : Fin n) (a : A) =>
    (if i ∈ S then X i a else 1) * (if i ∈ T then Y i a else 1))]
  by_cases hST : S = T
  · subst T
    rw [ite_eq_left rfl]
    have hi (i : Fin n) : (∑ a, μ i a *
        ((if i ∈ S then X i a else 1) * (if i ∈ S then Y i a else 1))) =
          if i ∈ S then ρ else 1 := by
      by_cases his : i ∈ S
      · simpa only [his, ite_true, ← mul_assoc] using hXY i
      · simpa [his] using hsum i
    simp only [hi]
    simp
  · rw [ite_eq_right hST]
    obtain ⟨i, hi⟩ : ∃ i, (i ∈ S ∧ i ∉ T) ∨ (i ∉ S ∧ i ∈ T) := by
      by_contra hn
      apply hST
      ext i
      have hi := not_exists.mp hn i
      tauto
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rcases hi with ⟨hiS, hiT⟩ | ⟨hiS, hiT⟩
    · simpa [hiS, hiT] using hX i
    · simpa [hiS, hiT] using hY i

private lemma tensor_mixed_polynomial_inner {A : Type*} [Fintype A] {n : ℕ}
    (μ X Y : Fin n → A → ℝ) (ρ : ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hX : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hY : ∀ i, (∑ a, μ i a * Y i a) = 0)
    (hXY : ∀ i, (∑ a, μ i a * X i a * Y i a) = ρ)
    (c d : Finset (Fin n) → ℝ) :
    tensorAverage μ (fun x => multilinearEval c (fun i => X i (x i)) *
      multilinearEval d (fun i => Y i (x i))) = ∑ S, ρ ^ S.card * c S * d S := by
  classical
  unfold multilinearEval
  simp_rw [Finset.sum_mul, Finset.mul_sum, tensorAverage_sum]
  apply Finset.sum_congr rfl
  intro S _
  have he (T : Finset (Fin n)) :
      tensorAverage μ (fun x => c S * (∏ i ∈ S, X i (x i)) * (d T * ∏ i ∈ T, Y i (x i))) =
        c S * d T * (if S = T then ρ ^ S.card else 0) := by
    rw [show (fun x : Fin n → A => c S * (∏ i ∈ S, X i (x i)) * (d T * ∏ i ∈ T, Y i (x i))) =
      (fun x : Fin n → A => (c S * d T) * ((∏ i ∈ S, X i (x i)) * (∏ i ∈ T, Y i (x i)))) by
        funext x; ring]
    rw [tensorAverage_const_mul, tensor_mixed_monomial_inner μ X Y ρ hsum hX hY hXY]
  simp only [he]
  simp
  ring

private lemma starVector_coordinate_product {l : ℕ} (r : ℝ) (i j : Fin 3) (s t : Fin l) :
    (∑ x : Fin l → TripleVote, starVectorWeight r x * tripleSign (x s) i * tripleSign (x t) j) =
      if s = t then (if i = j then 1 else r) else 0 := by
  classical
  let μ : Fin l → TripleVote → ℝ := fun _ => starBitWeight r
  let X : Fin l → TripleVote → ℝ := fun _ v => tripleSign v i
  let Y : Fin l → TripleVote → ℝ := fun _ v => tripleSign v j
  have h := tensor_mixed_monomial_inner μ X Y (if i = j then 1 else r)
    (fun _ => starBitWeight_sum r) (fun _ => starBitWeight_mean r i)
    (fun _ => starBitWeight_mean r j) (fun _ => starBitWeight_covariance r i j) {s} {t}
  simpa only [Finset.prod_singleton, Finset.singleton_inj, Finset.card_singleton, pow_one,
    tensorAverage, μ, X, Y, starVectorWeight, mul_assoc] using h

private lemma starVector_linear_covariance {l : ℕ} (r : ℝ) (i j : Fin 3) (a b : Fin l → ℝ) :
    (∑ x : Fin l → TripleVote, starVectorWeight r x * vectorLinearValue a (vectorProjection i x) *
      vectorLinearValue b (vectorProjection j x)) = (if i = j then 1 else r) * ∑ s, a s * b s := by
  classical
  unfold vectorLinearValue vectorProjection
  simp only [tripleBool_sign]
  have he (x : Fin l → TripleVote) :
      starVectorWeight r x * (∑ s, a s * tripleSign (x s) i) * (∑ t, b t * tripleSign (x t) j) =
        ∑ s, ∑ t, (a s * b t) * (starVectorWeight r x * tripleSign (x s) i * tripleSign (x t) j) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro t _
    ring
  simp only [he]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2
    ext s
    rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, starVector_coordinate_product]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ite_false]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    ring

private lemma tensor_polynomial_mean {A : Type*} [Fintype A] {n : ℕ} (μ X : Fin n → A → ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1) (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (c : Finset (Fin n) → ℝ) :
    tensorAverage μ (fun x => multilinearEval c (fun i => X i (x i))) = c ∅ := by
  classical
  unfold multilinearEval
  rw [tensorAverage_sum]
  have he (S : Finset (Fin n)) :
      tensorAverage μ (fun x => c S * ∏ i ∈ S, X i (x i)) = if S = ∅ then c S else 0 := by
    rw [tensorAverage_const_mul]
    have hprod : (fun x : Fin n → A => ∏ i ∈ S, X i (x i)) =
      (fun x => ∏ i : Fin n, if i ∈ S then X i (x i) else 1) := by funext x; simp
    rw [hprod, tensorAverage_prod μ (fun (i : Fin n) (a : A) => if i ∈ S then X i a else 1)]
    by_cases hs : S = ∅
    · subst S
      simp [hsum]
    · rw [ite_eq_right hs]
      obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hs
      have hz : (∏ j, ∑ a, μ j a * if j ∈ S then X j a else 1) = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ i)
        simp only [hi, ite_true, hmean]
      rw [hz, mul_zero]
  simp only [he]
  simp

private noncomputable def smoothedPolynomial {n : ℕ} (t : ℝ) (f : BooleanCube n → ℝ)
    (z : Fin n → ℝ) : ℝ := multilinearEval (fun S => t ^ S.card * walshCoefficient f S) z

private noncomputable def truncatedPolynomial {n : ℕ} (d : ℕ) (t : ℝ) (f : BooleanCube n → ℝ)
    (z : Fin n → ℝ) : ℝ :=
  multilinearEval (truncateCoefficient d (fun S => t ^ S.card * walshCoefficient f S)) z

private lemma smoothedPolynomial_on_cube {n : ℕ} (t : ℝ) (f : BooleanCube n → ℝ) (x : BooleanCube n) :
    smoothedPolynomial t f (fun i => boolSign (x i)) = cubeNoise t f x := by
  exact (cubeNoise_spectral t f x).symm

private lemma truncatedPolynomial_mean {A : Type*} [Fintype A] {n : ℕ} (μ X : Fin n → A → ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1) (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (d : ℕ) (t : ℝ) (f : BooleanCube n → ℝ) :
    tensorAverage μ (fun x => truncatedPolynomial d t f (fun i => X i (x i))) = cubeAverage f := by
  unfold truncatedPolynomial
  rw [tensor_polynomial_mean μ X hsum hmean]
  simp [truncateCoefficient, walshCoefficient_empty]

private lemma clipped_distance_minimal (x y : ℝ) (hy : 0 ≤ y ∧ y ≤ 1) :
    (x - unitClip x) ^ 2 ≤ (x - y) ^ 2 := by
  by_cases hx0 : x ≤ 0
  · have he : unitClip x = 0 := by simp [unitClip, min_eq_right (by linarith : x ≤ 1), max_eq_left hx0]
    rw [he]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hx0 hy.1, sq_nonneg y]
  · by_cases hx1 : 1 ≤ x
    · have he : unitClip x = 1 := by simp [unitClip, min_eq_left hx1]
      rw [he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hy.2), sq_nonneg (1 - y)]
    · rw [unitClip_of_mem x ⟨le_of_not_ge hx0, le_of_not_ge hx1⟩, sub_self]
      simpa using sq_nonneg (x - y)

private lemma noise_coefficient_energy_le {n : ℕ} (t : ℝ) (ht : |t| ≤ 1) (c : Finset (Fin n) → ℝ) :
    coefficientEnergy (fun S => t ^ S.card * c S) ≤ coefficientEnergy c := by
  apply Finset.sum_le_sum
  intro S _
  rw [mul_pow]
  have hp : (t ^ S.card) ^ 2 ≤ 1 := by
    have h := pow_le_one₀ (n := S.card) (abs_nonneg t) ht
    have h2 := pow_le_pow_left₀ (pow_nonneg (abs_nonneg t) S.card) h 2
    rw [← abs_pow, sq_abs, one_pow] at h2
    exact h2
  exact (mul_le_mul_of_nonneg_right hp (sq_nonneg _)).trans_eq (one_mul _)

private lemma truncatedPolynomial_energy_le {A : Type*} [Fintype A] {n : ℕ} (μ X : Fin n → A → ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (d : ℕ) (t : ℝ) (ht : |t| ≤ 1) (f : BooleanCube n → ℝ) :
    tensorAverage μ (fun x => truncatedPolynomial d t f (fun i => X i (x i)) ^ 2) ≤
      cubeAverage (fun x => f x ^ 2) := by
  unfold truncatedPolynomial
  simp only [pow_two]
  rw [tensor_multilinear_parseval μ X hsum hmean hsecond]
  simp only [← pow_two]
  change coefficientEnergy (truncateCoefficient d (fun S => t ^ S.card * walshCoefficient f S)) ≤ _
  rw [← walshCoefficient_energy]
  exact (truncateCoefficient_energy _ _).trans (noise_coefficient_energy_le t ht _)

private lemma truncatedPolynomial_tail {A : Type*} [Fintype A] {n : ℕ} (μ X : Fin n → A → ℝ)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (d : ℕ) (t : ℝ) (ht : |t| ≤ 1) (f : BooleanCube n → ℝ) :
    tensorAverage μ (fun x => (truncatedPolynomial d t f (fun i => X i (x i)) -
      smoothedPolynomial t f (fun i => X i (x i))) ^ 2) ≤
        (t ^ d) ^ 2 * cubeAverage (fun x => f x ^ 2) := by
  have he : (fun x : Fin n → A => (truncatedPolynomial d t f (fun i => X i (x i)) -
      smoothedPolynomial t f (fun i => X i (x i))) ^ 2) =
      (fun x : Fin n → A => (smoothedPolynomial t f (fun i => X i (x i)) -
        truncatedPolynomial d t f (fun i => X i (x i))) ^ 2) := by funext x; ring
  rw [he]
  unfold truncatedPolynomial smoothedPolynomial
  rw [tensor_multilinear_difference_energy μ X hsum hmean hsecond]
  simpa only [walshCoefficient_energy] using noise_truncation_energy (walshCoefficient f) d t ht

private lemma truncatedPolynomial_clipping_of_bounded {A : Type*} [Fintype A] {n : ℕ}
    (μ X : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (d : ℕ) (t : ℝ) (ht : |t| ≤ 1) (f : BooleanCube n → ℝ)
    (hf : ∀ x : Fin n → A,
      0 ≤ smoothedPolynomial t f (fun i => X i (x i)) ∧
      smoothedPolynomial t f (fun i => X i (x i)) ≤ 1) :
    tensorAverage μ (fun x =>
      (truncatedPolynomial d t f (fun i => X i (x i)) -
        unitClip (truncatedPolynomial d t f (fun i => X i (x i)))) ^ 2) ≤
      (t ^ d) ^ 2 * cubeAverage (fun x => f x ^ 2) := by
  exact (tensorAverage_mono μ hμ _ _ (fun x => clipped_distance_minimal _ _ (hf x))).trans
    (truncatedPolynomial_tail μ X hsum hmean hsecond d t ht f)

private lemma clipping_for_boolean_model {A : Type*} [Fintype A] {n : ℕ}
    (μ X : Fin n → A → ℝ) (hμ : ∀ i a, 0 ≤ μ i a)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hmean : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hsecond : ∀ i, (∑ a, μ i a * X i a ^ 2) = 1)
    (hbool : ∀ i a, ∃ b : Bool, X i a = boolSign b)
    (d : ℕ) (t : ℝ) (ht : |t| ≤ 1) (f : BooleanCube n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) :
    tensorAverage μ (fun x =>
      (truncatedPolynomial d t f (fun i => X i (x i)) -
        unitClip (truncatedPolynomial d t f (fun i => X i (x i)))) ^ 2) ≤ (t ^ d) ^ 2 := by
  classical
  have hb : ∀ x : Fin n → A,
      0 ≤ smoothedPolynomial t f (fun i => X i (x i)) ∧
      smoothedPolynomial t f (fun i => X i (x i)) ≤ 1 := by
    intro x
    choose b hb using fun i => hbool i (x i)
    simp only [hb, smoothedPolynomial_on_cube]
    exact cubeNoise_mem_unit_interval t ht f hf b
  have h := truncatedPolynomial_clipping_of_bounded μ X hμ hsum hmean hsecond d t ht f hb
  exact h.trans ((mul_le_mul_of_nonneg_left (cubeAverage_unit_sq_le_one f hf) (sq_nonneg _)).trans_eq (mul_one _))

private noncomputable def latentFinCoefficient (μ : TripleVote → ℝ) (α : ℝ) (i : Fin 3)
    (l : Fin (Fintype.card LatentIndex)) : ℝ :=
  alignedCoefficient μ α i ((Fintype.equivFin LatentIndex).symm l)

private lemma latentFinCoefficient_norm (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (i : Fin 3) :
    (∑ l, latentFinCoefficient μ α i l ^ 2) = 1 := by
  unfold latentFinCoefficient
  rw [Equiv.sum_comp (Fintype.equivFin LatentIndex).symm (fun l => alignedCoefficient μ α i l ^ 2)]
  exact alignedCoefficient_norm μ α hα hα1 hμ hmin hsum i

private lemma latentFinCoefficient_inner (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (i j : Fin 3) :
    (∑ l, latentFinCoefficient μ α i l * latentFinCoefficient μ α j l) =
      (tripleCovariance μ i j - if i = j then 2 * α else 0) / (1 - 2 * α) := by
  unfold latentFinCoefficient
  rw [Equiv.sum_comp (Fintype.equivFin LatentIndex).symm
    (fun l => alignedCoefficient μ α i l * alignedCoefficient μ α j l)]
  exact alignedCoefficient_inner μ α hα hα1 hμ hmin hsum i j

private lemma latentFin_first_value (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (x : BooleanCube (Fintype.card LatentIndex)) :
    vectorLinearValue (latentFinCoefficient μ α 0) x =
      boolSign (x ((Fintype.equivFin LatentIndex) (Sum.inr 1))) := by
  classical
  unfold vectorLinearValue latentFinCoefficient
  simp only [alignedCoefficient_first μ α hα hα1 hμ hmin hsum]
  have he (l : Fin (Fintype.card LatentIndex)) :
      (Fintype.equivFin LatentIndex).symm l = Sum.inr 1 ↔
        l = (Fintype.equivFin LatentIndex) (Sum.inr 1) :=
    (Fintype.equivFin LatentIndex).symm_apply_eq
  simp [he]

private noncomputable def latentStarValue (μ : TripleVote → ℝ) (α : ℝ) (i : Fin 3)
    (v : Fin (Fintype.card LatentIndex) → TripleVote) : ℝ :=
  vectorLinearValue (latentFinCoefficient μ α i) (vectorProjection i v)

private lemma latentStarValue_covariance (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (i j : Fin 3) (hij : i ≠ j) :
    (∑ v, starVectorWeight (1 - 2 * α) v * latentStarValue μ α i v * latentStarValue μ α j v) =
      tripleCovariance μ i j := by
  unfold latentStarValue
  rw [starVector_linear_covariance, ite_eq_right hij,
    latentFinCoefficient_inner μ α hα hα1 hμ hmin hsum, ite_eq_right hij, sub_zero]
  exact mul_div_cancel₀ _ (by linarith)

private lemma latentStarValue_moments (μ : TripleVote → ℝ) (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6)
    (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (i : Fin 3) :
    (∑ v, starVectorWeight (1 - 2 * α) v * latentStarValue μ α i v) = 0 ∧
    (∑ v, starVectorWeight (1 - 2 * α) v * latentStarValue μ α i v ^ 2) = 1 ∧
    (∑ v, starVectorWeight (1 - 2 * α) v * latentStarValue μ α i v ^ 3) = 0 ∧
    (∑ v, starVectorWeight (1 - 2 * α) v * latentStarValue μ α i v ^ 4) ≤ 3 ∧
    (∑ v, starVectorWeight (1 - 2 * α) v * |latentStarValue μ α i v| ^ 3) ≤ 2 := by
  exact starVectorValue_moments (1 - 2 * α) i (latentFinCoefficient μ α i)
    (latentFinCoefficient_norm μ α hα hα1 hμ hmin hsum i)

private noncomputable def cyclePolynomial (a b c : ℝ) : ℝ := a * b * c + (1 - a) * (1 - b) * (1 - c)

private lemma cyclePolynomial_expansion (a b c : ℝ) :
    cyclePolynomial a b c = 1 - a - b - c + a * b + b * c + c * a := by
  unfold cyclePolynomial
  ring

private lemma cyclePolynomial_boolean (a b c : Bool) :
    cyclePolynomial (if a then 1 else 0) (if b then 1 else 0) (if c then 1 else 0) =
      if a = b ∧ b = c then 1 else 0 := by
  cases a <;> cases b <;> cases c <;> norm_num [cyclePolynomial]

private noncomputable def threeParadox {n : ℕ} (μ : TripleVote → ℝ)
    (f g h : BooleanCube n → ℝ) : ℝ :=
  tensorAverage (fun _ : Fin n => μ) (fun x => cyclePolynomial
    (f (fun i => (x i).1)) (g (fun i => (x i).2.1)) (h (fun i => (x i).2.2)))

private lemma triple_balanced_marginal (μ : TripleVote → ℝ)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (i : Fin 3) (b : Bool) :
    (∑ v, if tripleBool v i = b then μ v else 0) = 1 / 2 := by
  classical
  have hm : (∑ v, μ v * boolSign (tripleBool v i)) = 0 := by
    have h := triple_first_moments μ hsym
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have he (v : TripleVote) : (if tripleBool v i = b then μ v else 0) =
      (μ v + boolSign b * (μ v * boolSign (tripleBool v i))) / 2 := by
    cases b <;> cases tripleBool v i <;> norm_num [boolSign]
  simp only [he]
  rw [← Finset.sum_div]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, hm]
  ring

private lemma triple_cube_marginal {n : ℕ} (μ : TripleVote → ℝ)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (i : Fin 3) (f : BooleanCube n → ℝ) :
    tensorAverage (fun _ : Fin n => μ) (fun x => f (fun j => tripleBool (x j) i)) = cubeAverage f := by
  rw [tensorAverage_pushforward _ (fun _ : Fin n => fun _ : Bool => (1 / 2 : ℝ))
    (fun _ v => tripleBool v i) (fun _ => triple_balanced_marginal μ hsum hsym i)]
  exact (cubeAverage_tensor f).symm

private lemma triple_pair_polynomial {n : ℕ} (μ : TripleVote → ℝ)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (i j : Fin 3) (f g : BooleanCube n → ℝ) :
    tensorAverage (fun _ : Fin n => μ) (fun x =>
      f (fun l => tripleBool (x l) i) * g (fun l => tripleBool (x l) j)) =
        jointAverage (tripleCovariance μ i j) f g := by
  have hmean (i : Fin 3) : (∑ v, μ v * tripleSign v i) = 0 := by
    have h := triple_first_moments μ hsym
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hrecon (f : BooleanCube n → ℝ) (x : Fin n → TripleVote) (i : Fin 3) :
      f (fun l => tripleBool (x l) i) =
        multilinearEval (walshCoefficient f) (fun l => tripleSign (x l) i) := by
    rw [walsh_reconstruction f]
    simp only [multilinearEval, walshCharacter, _root_.BooleanCube.cubeChi, tripleBool_sign]
  simp only [hrecon]
  rw [tensor_mixed_polynomial_inner (fun _ : Fin n => μ)
    (fun _ v => tripleSign v i) (fun _ v => tripleSign v j) (tripleCovariance μ i j)
    (fun _ => hsum) (fun _ => hmean i) (fun _ => hmean j)]
  · exact (joint_fourier_formula _ f g).symm
  · intro l
    unfold tripleCovariance tripleExpectation
    congr 1
    funext v
    ring

private lemma threeParadox_expansion {n : ℕ} (μ : TripleVote → ℝ)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (f g h : BooleanCube n → ℝ) :
    threeParadox μ f g h = 1 - cubeAverage f - cubeAverage g - cubeAverage h +
      jointAverage (tripleCovariance μ 0 1) f g +
      jointAverage (tripleCovariance μ 1 2) g h +
      jointAverage (tripleCovariance μ 2 0) h f := by
  unfold threeParadox
  simp only [cyclePolynomial_expansion, tensorAverage_add, tensorAverage_sub,
    tensorAverage_const _ (fun _ => hsum)]
  have he0 (x : Fin n → TripleVote) : (fun l => (x l).1) = fun l => tripleBool (x l) 0 := rfl
  have he1 (x : Fin n → TripleVote) : (fun l => (x l).2.1) = fun l => tripleBool (x l) 1 := rfl
  have he2 (x : Fin n → TripleVote) : (fun l => (x l).2.2) = fun l => tripleBool (x l) 2 := rfl
  simp only [he0, he1, he2, triple_cube_marginal μ hsum hsym, triple_pair_polynomial μ hsum hsym]

private lemma mean_trichotomy_product (a b c ε : ℝ)
    (_ha : 0 ≤ a ∧ a ≤ 1) (_hb : 0 ≤ b ∧ b ≤ 1) (_hc : 0 ≤ c ∧ c ≤ 1)
    (_hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hab : ¬ (a < ε ∧ 1 - ε < b) ∧ ¬ (b < ε ∧ 1 - ε < a))
    (hbc : ¬ (b < ε ∧ 1 - ε < c) ∧ ¬ (c < ε ∧ 1 - ε < b))
    (hca : ¬ (c < ε ∧ 1 - ε < a) ∧ ¬ (a < ε ∧ 1 - ε < c)) :
    (ε ≤ a ∧ ε ≤ b ∧ ε ≤ c) ∨ (a ≤ 1 - ε ∧ b ≤ 1 - ε ∧ c ≤ 1 - ε) := by
  by_cases he : ε ≤ a ∧ ε ≤ b ∧ ε ≤ c
  · exact Or.inl he
  · right
    by_cases ha' : a < ε
    · refine ⟨by linarith, ?_, ?_⟩
      · exact le_of_not_gt (fun hb' => hab.1 ⟨ha', hb'⟩)
      · exact le_of_not_gt (fun hc' => hca.2 ⟨ha', hc'⟩)
    · by_cases hb' : b < ε
      · refine ⟨?_, by linarith, ?_⟩
        · exact le_of_not_gt (fun ha'' => hab.2 ⟨hb', ha''⟩)
        · exact le_of_not_gt (fun hc' => hbc.1 ⟨hb', hc'⟩)
      · have hc' : c < ε := by
          by_contra hn
          exact he ⟨le_of_not_gt ha', le_of_not_gt hb', le_of_not_gt hn⟩
        refine ⟨?_, ?_, by linarith⟩
        · exact le_of_not_gt (fun ha'' => hca.1 ⟨hc', ha''⟩)
        · exact le_of_not_gt (fun hb'' => hbc.2 ⟨hc', hb''⟩)

private lemma mean_six_opposites (a b c ε η : ℝ) (_hη : 0 ≤ η)
    (hab : ¬ (a < ε ∧ 1 - ε < b) ∧ ¬ (b < ε ∧ 1 - ε < a))
    (hbc : ¬ (b < ε ∧ 1 - ε < c) ∧ ¬ (c < ε ∧ 1 - ε < b))
    (hca : ¬ (c < ε ∧ 1 - ε < a) ∧ ¬ (a < ε ∧ 1 - ε < c))
    (x y z : ℝ) (hx : |x - a| ≤ η) (hy : |y - b| ≤ η) (hz : |z - c| ≤ η) :
    (¬ (x < ε - η ∧ 1 - (ε - η) < y) ∧ ¬ (y < ε - η ∧ 1 - (ε - η) < x)) ∧
    (¬ (y < ε - η ∧ 1 - (ε - η) < z) ∧ ¬ (z < ε - η ∧ 1 - (ε - η) < y)) ∧
    (¬ (z < ε - η ∧ 1 - (ε - η) < x) ∧ ¬ (x < ε - η ∧ 1 - (ε - η) < z)) := by
  have hx' := abs_le.mp hx
  have hy' := abs_le.mp hy
  have hz' := abs_le.mp hz
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨h1, h2⟩
    exact hab.1 ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact hab.2 ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact hbc.1 ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact hbc.2 ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact hca.1 ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact hca.2 ⟨by linarith, by linarith⟩

private lemma starVector_cycle_bound (l m n : ℕ) (r ε : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 - 1 / (2 : ℝ) ^ m) (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (f g h : (Fin n → BooleanCube l) → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (hab : ¬ (tensorAverage (fun _ : Fin n => signVectorWeight) f < ε ∧
      1 - ε < tensorAverage (fun _ : Fin n => signVectorWeight) g) ∧
      ¬ (tensorAverage (fun _ : Fin n => signVectorWeight) g < ε ∧
      1 - ε < tensorAverage (fun _ : Fin n => signVectorWeight) f))
    (hbc : ¬ (tensorAverage (fun _ : Fin n => signVectorWeight) g < ε ∧
      1 - ε < tensorAverage (fun _ : Fin n => signVectorWeight) h) ∧
      ¬ (tensorAverage (fun _ : Fin n => signVectorWeight) h < ε ∧
      1 - ε < tensorAverage (fun _ : Fin n => signVectorWeight) g))
    (hca : ¬ (tensorAverage (fun _ : Fin n => signVectorWeight) h < ε ∧
      1 - ε < tensorAverage (fun _ : Fin n => signVectorWeight) f) ∧
      ¬ (tensorAverage (fun _ : Fin n => signVectorWeight) f < ε ∧
      1 - ε < tensorAverage (fun _ : Fin n => signVectorWeight) h)) :
    ε ^ (3 * 2 ^ m) ≤ tensorAverage (fun _ : Fin n => starVectorWeight r)
      (fun x : Fin n → Fin l → TripleVote => cyclePolynomial
        (f (fun i => vectorProjection 0 (x i)))
        (g (fun i => vectorProjection 1 (x i)))
        (h (fun i => vectorProjection 2 (x i)))) := by
  have hr1 : r ≤ 1 := by
    have h0 : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    linarith
  have hw0 : ∀ i x, 0 ≤ (fun _ : Fin n => @signVectorWeight (Fin l) _ ) i x :=
    fun i x => signVectorWeight_nonneg x
  have hws : ∀ _i : Fin n, (∑ x : BooleanCube l, signVectorWeight x) = 1 := fun _ => signVectorWeight_sum
  have hm := mean_trichotomy_product _ _ _ ε
    (tensorAverage_unit_mean_bound _ hw0 hws f hf)
    (tensorAverage_unit_mean_bound _ hw0 hws g hg)
    (tensorAverage_unit_mean_bound _ hw0 hws h hh) hε hε1 hab hbc hca
  have hpow (a b c : ℝ) (ha : ε ≤ a) (hb : ε ≤ b) (hc : ε ≤ c) :
      ε ^ (3 * 2 ^ m) ≤ a ^ (2 ^ m) * b ^ (2 ^ m) * c ^ (2 ^ m) := by
    have ha0 : 0 ≤ a := hε.le.trans ha
    have hb0 : 0 ≤ b := hε.le.trans hb
    have hp := mul_le_mul
      (mul_le_mul (pow_le_pow_left₀ hε.le ha (2 ^ m)) (pow_le_pow_left₀ hε.le hb (2 ^ m))
        (pow_nonneg hε.le (2 ^ m)) (pow_nonneg ha0 (2 ^ m)))
      (pow_le_pow_left₀ hε.le hc (2 ^ m)) (pow_nonneg hε.le (2 ^ m))
      (mul_nonneg (pow_nonneg ha0 (2 ^ m)) (pow_nonneg hb0 (2 ^ m)))
    simpa only [← pow_add, show 2 ^ m + 2 ^ m + 2 ^ m = 3 * 2 ^ m by omega] using hp
  rcases hm with hm | hm
  · apply (hpow _ _ _ hm.1 hm.2.1 hm.2.2).trans
    apply (starVector_reverse_unit_product l m n r hr0 hr f g h hf hg hh).trans
    apply tensorAverage_mono _ (fun _ => starVectorWeight_nonneg r hr0 hr1)
    intro x
    unfold cyclePolynomial
    exact le_add_of_nonneg_right (mul_nonneg (mul_nonneg (sub_nonneg.mpr (hf _).2)
      (sub_nonneg.mpr (hg _).2)) (sub_nonneg.mpr (hh _).2))
  · have hfc : ∀ x, 0 ≤ 1 - f x ∧ 1 - f x ≤ 1 := fun x => ⟨by linarith [(hf x).2], by linarith [(hf x).1]⟩
    have hgc : ∀ x, 0 ≤ 1 - g x ∧ 1 - g x ≤ 1 := fun x => ⟨by linarith [(hg x).2], by linarith [(hg x).1]⟩
    have hhc : ∀ x, 0 ≤ 1 - h x ∧ 1 - h x ≤ 1 := fun x => ⟨by linarith [(hh x).2], by linarith [(hh x).1]⟩
    have hcavg (f : (Fin n → BooleanCube l) → ℝ) :
        tensorAverage (fun _ : Fin n => signVectorWeight) (fun x => 1 - f x) =
          1 - tensorAverage (fun _ : Fin n => signVectorWeight) f := by
      rw [tensorAverage_sub, tensorAverage_const _ hws]
    have hb := hpow
      (tensorAverage (fun _ : Fin n => signVectorWeight) (fun x => 1 - f x))
      (tensorAverage (fun _ : Fin n => signVectorWeight) (fun x => 1 - g x))
      (tensorAverage (fun _ : Fin n => signVectorWeight) (fun x => 1 - h x))
      (by rw [hcavg]; linarith [hm.1]) (by rw [hcavg]; linarith [hm.2.1]) (by rw [hcavg]; linarith [hm.2.2])
    apply hb.trans
    apply (starVector_reverse_unit_product l m n r hr0 hr (fun x => 1 - f x) (fun x => 1 - g x)
      (fun x => 1 - h x) hfc hgc hhc).trans
    apply tensorAverage_mono _ (fun _ => starVectorWeight_nonneg r hr0 hr1)
    intro x
    unfold cyclePolynomial
    exact le_add_of_nonneg_left (mul_nonneg (mul_nonneg (hf _).1 (hg _).1) (hh _).1)

private lemma truncated_polynomial_correlation_tail {A : Type*} [Fintype A] {n : ℕ}
    (μ X Y : Fin n → A → ℝ) (ρ t : ℝ) (d : ℕ)
    (hsum : ∀ i, (∑ a, μ i a) = 1)
    (hX : ∀ i, (∑ a, μ i a * X i a) = 0)
    (hY : ∀ i, (∑ a, μ i a * Y i a) = 0)
    (hXY : ∀ i, (∑ a, μ i a * X i a * Y i a) = ρ)
    (hρ : |ρ| ≤ 1) (ht : |t| ≤ 1) (f g : BooleanCube n → ℝ)
    (hf : cubeAverage (fun x => f x ^ 2) ≤ 1) (hg : cubeAverage (fun x => g x ^ 2) ≤ 1) :
    |jointAverage ρ (cubeNoise t f) (cubeNoise t g) -
      tensorAverage μ (fun x => truncatedPolynomial d t f (fun i => X i (x i)) *
        truncatedPolynomial d t g (fun i => Y i (x i)))| ≤ (t ^ d) ^ 2 := by
  classical
  unfold truncatedPolynomial
  rw [tensor_mixed_polynomial_inner μ X Y ρ hsum hX hY hXY]
  simp only [joint_fourier_formula, walshCoefficient_cubeNoise]
  rw [← Finset.sum_sub_distrib]
  have hsum : (∑ S, |walshCoefficient f S * walshCoefficient g S|) ≤ 1 := by
    have hc := coefficientEnergy_cauchy (walshCoefficient f) (walshCoefficient g)
    rw [walshCoefficient_energy, walshCoefficient_energy] at hc
    have h1 := Real.sqrt_le_one.mpr hf
    have h2 := Real.sqrt_le_one.mpr hg
    have hn1 := Real.sqrt_nonneg (cubeAverage (fun x => f x ^ 2))
    have hn2 := Real.sqrt_nonneg (cubeAverage (fun x => g x ^ 2))
    exact hc.trans (by nlinarith)
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ S : Finset (Fin n), (t ^ d) ^ 2 * |walshCoefficient f S * walshCoefficient g S| := by
      apply Finset.sum_le_sum
      intro S _
      by_cases hd : S.card ≤ d
      · simp only [truncateCoefficient, hd, ite_true, sub_self, abs_zero]
        exact mul_nonneg (sq_nonneg _) (abs_nonneg _)
      · simp only [truncateCoefficient, hd, ite_false, mul_zero, sub_zero]
        have htp : (t ^ S.card) ^ 2 ≤ (t ^ d) ^ 2 := by
          have h := pow_le_pow_of_le_one (abs_nonneg t) ht (le_of_not_ge hd)
          have h2 := pow_le_pow_left₀ (pow_nonneg (abs_nonneg t) S.card) h 2
          have ha : |t| ^ S.card = |t ^ S.card| := (abs_pow _ _).symm
          have hb : |t| ^ d = |t ^ d| := (abs_pow _ _).symm
          rw [ha, hb, sq_abs, sq_abs] at h2
          exact h2
        have hrp : |ρ ^ S.card| ≤ 1 := by simpa only [abs_pow] using pow_le_one₀ (abs_nonneg ρ) hρ
        have he : |ρ ^ S.card * (t ^ S.card * walshCoefficient f S) *
            (t ^ S.card * walshCoefficient g S)| =
          |ρ ^ S.card| * (t ^ S.card) ^ 2 * |walshCoefficient f S * walshCoefficient g S| := by
          rw [← abs_of_nonneg (sq_nonneg (t ^ S.card)), ← abs_mul, ← abs_mul]
          congr 1
          ring
        rw [he]
        have hh : |ρ ^ S.card| * (t ^ S.card) ^ 2 ≤ (t ^ d) ^ 2 :=
          (mul_le_mul_of_nonneg_right hrp (sq_nonneg _)).trans (by simpa using htp)
        exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
    _ = (t ^ d) ^ 2 * (∑ S, |walshCoefficient f S * walshCoefficient g S|) := (Finset.mul_sum _ _ _).symm
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_left hsum (sq_nonneg (t ^ d))

private lemma latentStar_marginal {n : ℕ} (_μ : TripleVote → ℝ) (α : ℝ) (i : Fin 3)
    (f : (Fin n → BooleanCube (Fintype.card LatentIndex)) → ℝ) :
    tensorAverage (fun _ : Fin n => starVectorWeight (1 - 2 * α))
      (fun x => f (fun j => vectorProjection i (x j))) =
        tensorAverage (fun _ : Fin n => signVectorWeight) f := by
  classical
  apply tensorAverage_pushforward _ _ (fun _ x => vectorProjection i x)
  intro j b
  have he := starVectorWeight_marginal (1 - 2 * α) i
    (fun x => if x = b then (1 : ℝ) else 0)
  have hleft : (∑ x : Fin (Fintype.card LatentIndex) → TripleVote,
      if vectorProjection i x = b then starVectorWeight (1 - 2 * α) x else 0) =
      ∑ x : Fin (Fintype.card LatentIndex) → TripleVote, starVectorWeight (1 - 2 * α) x *
        (if vectorProjection i x = b then 1 else 0) := by
    simp only [mul_ite, mul_one, mul_zero]
  rw [hleft, he]
  simp [cubeAverage, signVectorWeight]

private lemma truncated_clipped_marginal_error {n : ℕ} (μ : TripleVote → ℝ) (α : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1 / 6) (hμ : ∀ v, 0 ≤ μ v)
    (hmin : ∀ v, legalTripleVote v → α ≤ μ v) (hsum : (∑ v, μ v) = 1)
    (i : Fin 3) (f : BooleanCube n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
    (d : ℕ) (τ t γ B : ℝ) (hτ : i = 0 ∨ ∀ j, cubeInfluence f j ≤ τ)
    (ht : |t| ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B) :
    |tensorAverage (fun _ : Fin n => signVectorWeight)
      (fun x => unitClip (truncatedPolynomial d t f
        (fun j => vectorLinearValue (latentFinCoefficient μ α i) (x j)))) - cubeAverage f| ≤
      Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) := by
  have hm := finiteAverage_linear_moments (latentFinCoefficient μ α i)
    (latentFinCoefficient_norm μ α hα hα1 hμ hmin hsum i)
  simp only [finiteAverage_as_weight] at hm
  have hv (j : Fin n) :
      (∑ x : BooleanCube (Fintype.card LatentIndex), signVectorWeight x *
        vectorLinearValue (latentFinCoefficient μ α i) x) = 0 := hm.1
  have h2 (j : Fin n) :
      (∑ x : BooleanCube (Fintype.card LatentIndex), signVectorWeight x *
        vectorLinearValue (latentFinCoefficient μ α i) x ^ 2) = 1 := hm.2.1
  have h3 (j : Fin n) :
      (∑ x : BooleanCube (Fintype.card LatentIndex), signVectorWeight x *
        vectorLinearValue (latentFinCoefficient μ α i) x ^ 3) = 0 := hm.2.2.1
  have h4 (j : Fin n) :
      (∑ x : BooleanCube (Fintype.card LatentIndex), signVectorWeight x *
        vectorLinearValue (latentFinCoefficient μ α i) x ^ 4) ≤ 3 := hm.2.2.2.1
  have ha (j : Fin n) :
      (∑ x : BooleanCube (Fintype.card LatentIndex), signVectorWeight x *
        |vectorLinearValue (latentFinCoefficient μ α i) x| ^ 3) ≤ 2 := hm.2.2.2.2
  have hc : tensorAverage (fun _ : Fin n => signVectorWeight) (fun x =>
      (truncatedPolynomial d t f (fun a => vectorLinearValue (latentFinCoefficient μ α i) (x a)) -
      unitClip (truncatedPolynomial d t f (fun a => vectorLinearValue (latentFinCoefficient μ α i) (x a)))) ^ 2) ≤
        2 * (t ^ d) ^ 2 + 2 * γ ^ 2 + (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ := by
    rcases hτ with hi | hlow
    · subst i
      have hbool : ∀ (a : Fin n) (x : BooleanCube (Fintype.card LatentIndex)),
          ∃ b : Bool, vectorLinearValue (latentFinCoefficient μ α 0) x = boolSign b := by
        intro a x
        exact ⟨_, latentFin_first_value μ α hα hα1 hμ hmin hsum x⟩
      apply (clipping_for_boolean_model (fun _ : Fin n => signVectorWeight)
        (fun _ x => vectorLinearValue (latentFinCoefficient μ α 0) x)
        (fun _ => signVectorWeight_nonneg) (fun _ => signVectorWeight_sum) hv h2 hbool d t ht f hf).trans
      have hn : 0 ≤ (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ := by positivity
      nlinarith [sq_nonneg (t ^ d), sq_nonneg γ]
    · exact clipping_for_finite_model_simple (fun _ : Fin n => signVectorWeight)
        (fun _ x => vectorLinearValue (latentFinCoefficient μ α i) x)
        (fun _ => signVectorWeight_nonneg) (fun _ => signVectorWeight_sum)
        hv h2 h3 h4 ha f hf d τ t γ B hlow ht hγ hB hderiv
  have he := tensor_clipping_mean_error (fun _ : Fin n => signVectorWeight)
    (fun _ => signVectorWeight_nonneg) (fun _ => signVectorWeight_sum)
    (fun x => truncatedPolynomial d t f (fun j => vectorLinearValue (latentFinCoefficient μ α i) (x j))) _ hc
  rw [truncatedPolynomial_mean _ _ (fun _ => signVectorWeight_sum) hv, abs_sub_comm] at he
  exact he

private lemma latent_clipped_correlation_error {n : ℕ} (μ : TripleVote → ℝ) (α : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1 / 6) (hμ : ∀ v, 0 ≤ μ v)
    (hmin : ∀ v, legalTripleVote v → α ≤ μ v) (hsum : (∑ v, μ v) = 1)
    (i j : Fin 3) (hij : i ≠ j) (f g : BooleanCube n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (d : ℕ) (τ t γ B : ℝ)
    (hτf : i = 0 ∨ ∀ a, cubeInfluence f a ≤ τ) (hτg : j = 0 ∨ ∀ a, cubeInfluence g a ≤ τ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B)
    (hρ : |tripleCovariance μ i j| < 1) :
    |jointAverage (tripleCovariance μ i j) f g -
      tensorAverage (fun _ : Fin n => starVectorWeight (1 - 2 * α))
        (fun x => unitClip (truncatedPolynomial d t f (fun a => latentStarValue μ α i (x a))) *
          unitClip (truncatedPolynomial d t g (fun a => latentStarValue μ α j (x a))))| ≤
      2 * (1 - t) / (1 - |tripleCovariance μ i j|) + (t ^ d) ^ 2 +
        2 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
          (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) := by
  let ν : Fin n → (Fin (Fintype.card LatentIndex) → TripleVote) → ℝ :=
    fun _ => starVectorWeight (1 - 2 * α)
  let X : Fin n → (Fin (Fintype.card LatentIndex) → TripleVote) → ℝ := fun _ => latentStarValue μ α i
  let Y : Fin n → (Fin (Fintype.card LatentIndex) → TripleVote) → ℝ := fun _ => latentStarValue μ α j
  have hν : ∀ a v, 0 ≤ ν a v := fun a v => starVectorWeight_nonneg _ (by linarith) (by linarith) v
  have hνsum : ∀ a, (∑ v, ν a v) = 1 := fun a => starVectorWeight_sum _ _
  have hi := latentStarValue_moments μ α hα hα1 hμ hmin hsum i
  have hj := latentStarValue_moments μ α hα hα1 hμ hmin hsum j
  have hxy : ∀ a, (∑ v, ν a v * X a v * Y a v) = tripleCovariance μ i j :=
    fun a => latentStarValue_covariance μ α hα hα1 hμ hmin hsum i j hij
  have ht : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have hf2 := cubeAverage_unit_sq_le_one f hf
  have hg2 := cubeAverage_unit_sq_le_one g hg
  let η := 2 * (t ^ d) ^ 2 + 2 * γ ^ 2 + (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ
  let P : (Fin n → Fin (Fintype.card LatentIndex) → TripleVote) → ℝ :=
    fun x => truncatedPolynomial d t f (fun a => X a (x a))
  let Q : (Fin n → Fin (Fintype.card LatentIndex) → TripleVote) → ℝ :=
    fun x => truncatedPolynomial d t g (fun a => Y a (x a))
  have hclipgen (k : Fin 3) (f : BooleanCube n → ℝ) (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1)
      (hk : k = 0 ∨ ∀ a, cubeInfluence f a ≤ τ) :
      tensorAverage ν (fun x =>
        (truncatedPolynomial d t f (fun a => latentStarValue μ α k (x a)) -
        unitClip (truncatedPolynomial d t f (fun a => latentStarValue μ α k (x a)))) ^ 2) ≤ η := by
    have hm := latentStarValue_moments μ α hα hα1 hμ hmin hsum k
    rcases hk with hk | hk
    · subst k
      have hbool : ∀ (a : Fin n) (x : Fin (Fintype.card LatentIndex) → TripleVote),
          ∃ b : Bool, latentStarValue μ α 0 x = boolSign b := by
        intro a x
        exact ⟨_, latentFin_first_value μ α hα hα1 hμ hmin hsum (vectorProjection 0 x)⟩
      apply (clipping_for_boolean_model ν (fun _ => latentStarValue μ α 0) hν hνsum
        (fun _ => hm.1) (fun _ => hm.2.1) hbool d t ht f hf).trans
      have hn : 0 ≤ (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ := by positivity
      dsimp [η]
      nlinarith [sq_nonneg (t ^ d), sq_nonneg γ]
    · exact clipping_for_finite_model_simple ν (fun _ => latentStarValue μ α k)
        hν hνsum (fun _ => hm.1) (fun _ => hm.2.1) (fun _ => hm.2.2.1)
        (fun _ => hm.2.2.2.1) (fun _ => hm.2.2.2.2) f hf d τ t γ B hk ht hγ hB hderiv
  have hfclip : tensorAverage ν (fun x => (P x - unitClip (P x)) ^ 2) ≤ η := hclipgen i f hf hτf
  have hgclip : tensorAverage ν (fun x => (Q x - unitClip (Q x)) ^ 2) ≤ η := hclipgen j g hg hτg
  have hP : tensorAverage ν (fun x => P x ^ 2) ≤ 1 :=
    (truncatedPolynomial_energy_le ν X hνsum (fun _ => hi.1) (fun _ => hi.2.1) d t ht f).trans hf2
  have hQ : tensorAverage ν (fun x => Q x ^ 2) ≤ 1 :=
    (truncatedPolynomial_energy_le ν Y hνsum (fun _ => hj.1) (fun _ => hj.2.1) d t ht g).trans hg2
  have hclip := tensor_clipping_correlation_error ν hν hνsum P Q hP hQ η hfclip hgclip
  have htail := truncated_polynomial_correlation_tail ν X Y (tripleCovariance μ i j) t d hνsum
    (fun _ => hi.1) (fun _ => hj.1) hxy hρ.le ht f g hf2 hg2
  have hsmooth := jointAverage_smoothing_bound (tripleCovariance μ i j) t hρ ht0 ht1 f g hf2 hg2
  have htri1 := abs_sub_le (jointAverage (tripleCovariance μ i j) f g)
    (jointAverage (tripleCovariance μ i j) (cubeNoise t f) (cubeNoise t g))
    (tensorAverage ν (fun x => P x * Q x))
  have htri2 := abs_sub_le (jointAverage (tripleCovariance μ i j) f g)
    (tensorAverage ν (fun x => P x * Q x))
    (tensorAverage ν (fun x => unitClip (P x) * unitClip (Q x)))
  change |jointAverage (tripleCovariance μ i j) f g -
    tensorAverage ν (fun x => unitClip (P x) * unitClip (Q x))| ≤ _
  change |jointAverage (tripleCovariance μ i j) (cubeNoise t f) (cubeNoise t g) -
    tensorAverage ν (fun x => P x * Q x)| ≤ _ at htail
  dsimp only [η] at hclip
  linarith

private lemma tripleCovariance_symm (μ : TripleVote → ℝ) (i j : Fin 3) :
    tripleCovariance μ i j = tripleCovariance μ j i := by
  unfold tripleCovariance
  congr 1
  funext v
  ring

private lemma tripleCovariance_bound (μ : TripleVote → ℝ) (α : ℝ)
    (hsum : (∑ v, μ v) = 1) (hμ : ∀ v, 0 ≤ μ v)
    (hmin : ∀ v, legalTripleVote v → α ≤ μ v) (i j : Fin 3) (hij : i ≠ j) :
    |tripleCovariance μ i j| ≤ 1 - 4 * α := by
  have h := triple_pair_correlation_bounds μ α hsum hμ hmin
  fin_cases i <;> fin_cases j
  · exact False.elim (hij rfl)
  · exact h.1
  · rw [tripleCovariance_symm]
    exact h.2.2
  · rw [tripleCovariance_symm]
    exact h.1
  · exact False.elim (hij rfl)
  · exact h.2.1
  · exact h.2.2
  · rw [tripleCovariance_symm]
    exact h.2.1
  · exact False.elim (hij rfl)

private lemma latent_clipped_correlation_error_uniform {n : ℕ} (μ : TripleVote → ℝ) (α : ℝ)
    (hα : 0 < α) (hα1 : α ≤ 1 / 6) (hμ : ∀ v, 0 ≤ μ v)
    (hmin : ∀ v, legalTripleVote v → α ≤ μ v) (hsum : (∑ v, μ v) = 1)
    (i j : Fin 3) (hij : i ≠ j) (f g : BooleanCube n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1)
    (d : ℕ) (τ t γ B : ℝ)
    (hτf : i = 0 ∨ ∀ a, cubeInfluence f a ≤ τ) (hτg : j = 0 ∨ ∀ a, cubeInfluence g a ≤ τ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B) :
    |jointAverage (tripleCovariance μ i j) f g -
      tensorAverage (fun _ : Fin n => starVectorWeight (1 - 2 * α))
        (fun x => unitClip (truncatedPolynomial d t f (fun a => latentStarValue μ α i (x a))) *
          unitClip (truncatedPolynomial d t g (fun a => latentStarValue μ α j (x a))))| ≤
      (1 - t) / (2 * α) + (t ^ d) ^ 2 +
        2 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
          (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) := by
  have hρ := tripleCovariance_bound μ α hsum hμ hmin i j hij
  have hρlt : |tripleCovariance μ i j| < 1 := by linarith
  apply (latent_clipped_correlation_error μ α hα hα1 hμ hmin hsum i j hij f g hf hg d τ t γ B
    hτf hτg ht0 ht1 hγ hB hderiv hρlt).trans
  have hden : 0 < 4 * α := by linarith
  have hb : 2 * (1 - t) / (1 - |tripleCovariance μ i j|) ≤ 2 * (1 - t) / (4 * α) := by
    apply div_le_div_of_nonneg_left (by linarith) hden
    linarith
  have he : 2 * (1 - t) / (4 * α) = (1 - t) / (2 * α) := by ring
  rw [he] at hb
  linarith

private lemma tensor_cycle_expansion {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (hsum : ∀ i, (∑ a, μ i a) = 1)
    (f g h : (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => cyclePolynomial (f x) (g x) (h x)) =
      1 - tensorAverage μ f - tensorAverage μ g - tensorAverage μ h +
        tensorAverage μ (fun x => f x * g x) + tensorAverage μ (fun x => g x * h x) +
          tensorAverage μ (fun x => h x * f x) := by
  simp only [cyclePolynomial_expansion, tensorAverage_add, tensorAverage_sub, tensorAverage_const μ hsum]

private lemma low_two_rules_bound {n : ℕ} (μ : TripleVote → ℝ) (α : ℝ)
    (hα : 0 < α) (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (f g h : BooleanCube n → ℝ)
    (hf : ∀ x, 0 ≤ f x ∧ f x ≤ 1) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1)
    (ε τ t γ B : ℝ) (m d : ℕ)
    (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (hτg : ∀ a, cubeInfluence g a ≤ τ) (hτh : ∀ a, cubeInfluence h a ≤ τ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B)
    (hm : 1 - 2 * α ≤ 1 - 1 / (2 : ℝ) ^ m)
    (hab : ¬ (cubeAverage f < ε ∧ 1 - ε < cubeAverage g) ∧
      ¬ (cubeAverage g < ε ∧ 1 - ε < cubeAverage f))
    (hbc : ¬ (cubeAverage g < ε ∧ 1 - ε < cubeAverage h) ∧
      ¬ (cubeAverage h < ε ∧ 1 - ε < cubeAverage g))
    (hca : ¬ (cubeAverage h < ε ∧ 1 - ε < cubeAverage f) ∧
      ¬ (cubeAverage f < ε ∧ 1 - ε < cubeAverage h))
    (hη : Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ ε / 2) :
    (ε / 2) ^ (3 * 2 ^ m) ≤ threeParadox μ f g h +
      3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) +
      9 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) := by
  have hα1 := triple_minimum_le μ α hsum hμ hmin
  let η := 2 * (t ^ d) ^ 2 + 2 * γ ^ 2 + (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ
  let L := Fintype.card LatentIndex
  let ν : Fin n → (Fin L → TripleVote) → ℝ := fun _ => starVectorWeight (1 - 2 * α)
  let u : Fin n → BooleanCube L → ℝ := fun _ => signVectorWeight
  let F : (Fin n → BooleanCube L) → ℝ := fun x => unitClip (truncatedPolynomial d t f
    (fun a => vectorLinearValue (latentFinCoefficient μ α 0) (x a)))
  let G : (Fin n → BooleanCube L) → ℝ := fun x => unitClip (truncatedPolynomial d t g
    (fun a => vectorLinearValue (latentFinCoefficient μ α 1) (x a)))
  let H : (Fin n → BooleanCube L) → ℝ := fun x => unitClip (truncatedPolynomial d t h
    (fun a => vectorLinearValue (latentFinCoefficient μ α 2) (x a)))
  have hF : ∀ x, 0 ≤ F x ∧ F x ≤ 1 := fun _ => unitClip_mem _
  have hG : ∀ x, 0 ≤ G x ∧ G x ≤ 1 := fun _ => unitClip_mem _
  have hH : ∀ x, 0 ≤ H x ∧ H x ≤ 1 := fun _ => unitClip_mem _
  have ht : |t| ≤ 1 := by rw [abs_of_nonneg ht0]; exact ht1
  have heF : |tensorAverage u F - cubeAverage f| ≤ Real.sqrt η :=
    truncated_clipped_marginal_error μ α hα hα1 hμ hmin hsum 0 f hf d τ t γ B
      (Or.inl rfl) ht hγ hB hderiv
  have heG : |tensorAverage u G - cubeAverage g| ≤ Real.sqrt η :=
    truncated_clipped_marginal_error μ α hα hα1 hμ hmin hsum 1 g hg d τ t γ B
      (Or.inr hτg) ht hγ hB hderiv
  have heH : |tensorAverage u H - cubeAverage h| ≤ Real.sqrt η :=
    truncated_clipped_marginal_error μ α hα hα1 hμ hmin hsum 2 h hh d τ t γ B
      (Or.inr hτh) ht hγ hB hderiv
  have hεhalf : 0 < ε / 2 := by linarith
  have hεhalf1 : ε / 2 < 1 / 2 := by linarith
  have hopp := mean_six_opposites (cubeAverage f) (cubeAverage g) (cubeAverage h) ε (ε / 2)
    (by linarith) hab hbc hca (tensorAverage u F) (tensorAverage u G) (tensorAverage u H)
    (heF.trans hη) (heG.trans hη) (heH.trans hη)
  have heps : ε - ε / 2 = ε / 2 := by ring
  rw [heps] at hopp
  have hlower := starVector_cycle_bound L m n (1 - 2 * α) (ε / 2)
    (by linarith) hm hεhalf hεhalf1 F G H hF hG hH hopp.1 hopp.2.1 hopp.2.2
  let F' : (Fin n → Fin L → TripleVote) → ℝ := fun x => F (fun a => vectorProjection 0 (x a))
  let G' : (Fin n → Fin L → TripleVote) → ℝ := fun x => G (fun a => vectorProjection 1 (x a))
  let H' : (Fin n → Fin L → TripleVote) → ℝ := fun x => H (fun a => vectorProjection 2 (x a))
  change (ε / 2) ^ (3 * 2 ^ m) ≤ tensorAverage ν (fun x => cyclePolynomial (F' x) (G' x) (H' x)) at hlower
  have hνsum : ∀ a, (∑ x, ν a x) = 1 := fun _ => starVectorWeight_sum _ _
  rw [tensor_cycle_expansion ν hνsum] at hlower
  have hmF : tensorAverage ν F' = tensorAverage u F := latentStar_marginal μ α 0 F
  have hmG : tensorAverage ν G' = tensorAverage u G := latentStar_marginal μ α 1 G
  have hmH : tensorAverage ν H' = tensorAverage u H := latentStar_marginal μ α 2 H
  rw [hmF, hmG, hmH] at hlower
  have hpFG := latent_clipped_correlation_error_uniform μ α hα hα1 hμ hmin hsum 0 1 (by norm_num)
    f g hf hg d τ t γ B (Or.inl rfl) (Or.inr hτg) ht0 ht1 hγ hB hderiv
  have hpGH := latent_clipped_correlation_error_uniform μ α hα hα1 hμ hmin hsum 1 2 (by norm_num)
    g h hg hh d τ t γ B (Or.inr hτg) (Or.inr hτh) ht0 ht1 hγ hB hderiv
  have hpHF := latent_clipped_correlation_error_uniform μ α hα hα1 hμ hmin hsum 2 0 (by norm_num)
    h f hh hf d τ t γ B (Or.inr hτh) (Or.inl rfl) ht0 ht1 hγ hB hderiv
  change |jointAverage (tripleCovariance μ 0 1) f g - tensorAverage ν (fun x => F' x * G' x)| ≤
    (1 - t) / (2 * α) + (t ^ d) ^ 2 + 2 * Real.sqrt η at hpFG
  change |jointAverage (tripleCovariance μ 1 2) g h - tensorAverage ν (fun x => G' x * H' x)| ≤
    (1 - t) / (2 * α) + (t ^ d) ^ 2 + 2 * Real.sqrt η at hpGH
  change |jointAverage (tripleCovariance μ 2 0) h f - tensorAverage ν (fun x => H' x * F' x)| ≤
    (1 - t) / (2 * α) + (t ^ d) ^ 2 + 2 * Real.sqrt η at hpHF
  have hfneg := neg_le_of_abs_le heF
  have hgneg := neg_le_of_abs_le heG
  have hhneg := neg_le_of_abs_le heH
  have hfgneg := neg_le_of_abs_le hpFG
  have hghneg := neg_le_of_abs_le hpGH
  have hhfneg := neg_le_of_abs_le hpHF
  rw [threeParadox_expansion μ hsum hsym]
  change (ε / 2) ^ (3 * 2 ^ m) ≤ _ + 3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) + 9 * Real.sqrt η
  linarith

private lemma dyadic_parameter_exists (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6) :
    ∃ m : ℕ, 1 ≤ m ∧ 1 / (2 : ℝ) ^ m ≤ 2 * α ∧
      (3 * 2 ^ m : ℕ) ≤ 1 / (2 * α ^ 2) := by
  have hx : 1 ≤ 1 / (2 * α) := (le_div_iff₀ (by linarith)).mpr (by linarith)
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near hx (show (1 : ℝ) < 2 by norm_num)
  by_cases he : (2 : ℝ) ^ n = 1 / (2 * α)
  · refine ⟨n, ?_, ?_, ?_⟩
    · by_contra hn
      have hzero : n = 0 := by omega
      rw [hzero, pow_zero] at he
      have hh := (eq_div_iff (show 2 * α ≠ 0 by linarith)).mp he
      linarith
    · rw [he]
      simp
    · have hh : (3 : ℝ) * 2 ^ n ≤ 1 / (2 * α ^ 2) := by
        rw [he]
        have hd : 0 < 2 * α ^ 2 := by positivity
        rw [le_div_iff₀ hd]
        field_simp
        nlinarith
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hh
  · refine ⟨n + 1, by omega, ?_, ?_⟩
    · apply (one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 1 / (2 * α)) hn2.le).trans
      simp
    · have hp : (3 : ℝ) * 2 ^ (n + 1) ≤ 3 / α := by
        rw [pow_succ]
        have hh := mul_le_mul_of_nonneg_right hn1 (show (0 : ℝ) ≤ 6 by norm_num)
        have he' : 1 / (2 * α) * 6 = 3 / α := by ring
        rw [he'] at hh
        nlinarith
      have hsmall : (3 : ℝ) / α ≤ 1 / (2 * α ^ 2) := by
        rw [div_le_div_iff₀ hα (by positivity : (0 : ℝ) < 2 * α ^ 2)]
        nlinarith
      simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hp.trans hsmall

private lemma low_parameter_error (α ε δ γ τ t B : ℝ) (m d : ℕ)
    (hα : 0 < α) (hα1 : α ≤ 1 / 6) (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (_hm : 1 ≤ m) (hδ : δ = (ε / 2) ^ (3 * 2 ^ m))
    (hγ : γ = δ / 1000) (ht : t = 1 - α * γ)
    (hd : 0 ≤ t ^ d ∧ t ^ d ≤ γ) (hB : 0 ≤ B)
    (hτ : Real.sqrt τ ≤ γ ^ 3 / (100 * (B + 1) * (d + 1) * (3 : ℝ) ^ d)) :
    0 < γ ∧ 0 ≤ t ∧ t ≤ 1 ∧
    Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ ε / 2 ∧
    3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) +
      9 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ δ / 2 := by
  have hδ0 : 0 < δ := by rw [hδ]; positivity
  have hp : 1 ≤ 3 * 2 ^ m := by have := Nat.one_le_pow m 2 (by norm_num); omega
  have hδle : δ ≤ ε / 2 := by
    rw [hδ]
    simpa only [pow_one] using pow_le_pow_of_le_one (show 0 ≤ ε / 2 by linarith)
      (show ε / 2 ≤ 1 by linarith) hp
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hγ1 : γ ≤ 1 := by rw [hγ]; linarith
  have hγe : 3 * γ ≤ ε / 2 := by rw [hγ]; linarith
  have ht0 : 0 ≤ t := by rw [ht]; nlinarith
  have ht1 : t ≤ 1 := by rw [ht]; nlinarith
  have hcoef : 0 ≤ (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) := by positivity
  have hmτ := mul_le_mul_of_nonneg_left hτ hcoef
  have hbound : (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) *
      (γ ^ 3 / (100 * (B + 1) * (d + 1) * (3 : ℝ) ^ d)) ≤ γ ^ 2 := by
    have hp3 : (0 : ℝ) < 3 ^ d := pow_pos (by norm_num) _
    have hB1 : 0 < B + 1 := by linarith
    have hd1 : (0 : ℝ) < d + 1 := by positivity
    field_simp
    nlinarith [sq_nonneg γ, mul_nonneg (sq_nonneg γ) hB,
      mul_nonneg (sq_nonneg γ) (Nat.cast_nonneg d),
      mul_nonneg (mul_nonneg (sq_nonneg γ) hB) (Nat.cast_nonneg d)]
  have heta : 2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ ≤ (3 * γ) ^ 2 := by
    have hs : (t ^ d) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hd.1 hd.2 2
    nlinarith [hmτ.trans hbound, sq_nonneg γ]
  have hsqrt : Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ 3 * γ :=
    (Real.sqrt_le_left (by linarith)).mpr heta
  refine ⟨hγ0, ht0, ht1, hsqrt.trans hγe, ?_⟩
  have ht' : (1 - t) / (2 * α) = γ / 2 := by rw [ht]; field_simp; ring
  rw [ht']
  have hsq : (t ^ d) ^ 2 ≤ γ ^ 2 := pow_le_pow_left₀ hd.1 hd.2 2
  have hδeq : δ = 1000 * γ := by rw [hγ]; ring
  nlinarith [sq_nonneg γ]

private def boolUnit (b : Bool) : ℝ := if b then 1 else 0

private noncomputable def cubeProbability {n : ℕ} (E : BooleanCube n → Prop) : ℝ := by
  classical
  exact cubeAverage (fun x => if E x then 1 else 0)

private lemma cubeProbability_eq_average {n : ℕ} (E : BooleanCube n → Prop) [DecidablePred E] :
    cubeProbability E = cubeAverage (fun x => if E x then 1 else 0) := by
  unfold cubeProbability
  congr 1
  funext x
  by_cases hx : E x <;> simp [hx]

private noncomputable def cubeDistance {n : ℕ} (f g : BooleanCube n → Bool) : ℝ :=
  cubeProbability (fun x => f x ≠ g x)

private noncomputable def booleanParadox {n : ℕ} (μ : TripleVote → ℝ)
    (f g h : BooleanCube n → Bool) : ℝ :=
  threeParadox μ (fun x => boolUnit (f x)) (fun x => boolUnit (g x)) (fun x => boolUnit (h x))

private noncomputable def booleanInfluence {n : ℕ} (f : BooleanCube n → Bool) (i : Fin n) : ℝ :=
  cubeInfluence (fun x => boolUnit (f x)) i

private lemma boolUnit_mem (b : Bool) : 0 ≤ boolUnit b ∧ boolUnit b ≤ 1 := by
  cases b <;> norm_num [boolUnit]

private lemma cubeProbability_nonneg {n : ℕ} (E : BooleanCube n → Prop) : 0 ≤ cubeProbability E := by
  classical
  apply cubeAverage_nonneg
  intro x
  split_ifs <;> norm_num

private lemma cubeProbability_true {n : ℕ} : cubeProbability (n := n) (fun _ => True) = 1 := by
  classical
  simp [cubeProbability, cubeAverage_const]

private lemma cubeProbability_mono {n : ℕ} {E H : BooleanCube n → Prop} (h : ∀ x, E x → H x) :
    cubeProbability E ≤ cubeProbability H := by
  classical
  apply cubeAverage_mono
  intro x
  by_cases he : E x
  · simp [he, h x he]
  · split_ifs <;> norm_num

private lemma cubeProbability_compl {n : ℕ} (E : BooleanCube n → Prop) :
    cubeProbability (fun x => ¬ E x) = 1 - cubeProbability E := by
  classical
  rw [cubeProbability_eq_average (fun x => ¬ E x), cubeProbability_eq_average E]
  have he : (fun x => if ¬ E x then (1 : ℝ) else 0) =
      (fun x => 1 - if E x then 1 else 0) := by
    funext x
    by_cases hx : E x <;> simp [hx]
  rw [he, cubeAverage_sub, cubeAverage_const]

private lemma cubeProbability_union {n : ℕ} (E H : BooleanCube n → Prop) :
    cubeProbability (fun x => E x ∨ H x) ≤ cubeProbability E + cubeProbability H := by
  classical
  unfold cubeProbability
  rw [← cubeAverage_add]
  apply cubeAverage_mono
  intro x
  by_cases he : E x <;> by_cases hh : H x <;> norm_num [he, hh]

private lemma cubeDistance_self {n : ℕ} (f : BooleanCube n → Bool) : cubeDistance f f = 0 := by
  classical
  simp [cubeDistance, cubeProbability, cubeAverage_const]

private lemma cubeDistance_symm {n : ℕ} (f g : BooleanCube n → Bool) : cubeDistance f g = cubeDistance g f := by
  classical
  unfold cubeDistance cubeProbability
  congr 1
  funext x
  by_cases h : f x = g x
  · simp [h]
  · simp [h, Ne.symm h]

private lemma cubeDistance_triangle {n : ℕ} (f g h : BooleanCube n → Bool) :
    cubeDistance f h ≤ cubeDistance f g + cubeDistance g h := by
  apply (cubeProbability_mono (H := fun x => f x ≠ g x ∨ g x ≠ h x) ?_).trans
    (cubeProbability_union _ _)
  intro x hx
  by_cases he : f x = g x
  · exact Or.inr (fun hh => hx (he.trans hh))
  · exact Or.inl he

private lemma cubeDistance_zero {n : ℕ} (f : BooleanCube n → Bool) :
    cubeDistance f (fun _ => false) = cubeAverage (fun x => boolUnit (f x)) := by
  classical
  unfold cubeDistance cubeProbability
  congr 1
  funext x
  cases h : f x <;> simp [h, boolUnit]

private lemma cubeDistance_one {n : ℕ} (f : BooleanCube n → Bool) :
    cubeDistance f (fun _ => true) = 1 - cubeAverage (fun x => boolUnit (f x)) := by
  classical
  have he : cubeDistance f (fun _ => true) = cubeProbability (fun x => ¬ f x ≠ false) := by
    unfold cubeDistance cubeProbability
    congr 1
    funext x
    cases h : f x <;> simp [h]
  rw [he, cubeProbability_compl, ← cubeDistance_zero]
  rfl

private lemma booleanParadox_indicator {n : ℕ} (μ : TripleVote → ℝ) (f g h : BooleanCube n → Bool) :
    booleanParadox μ f g h = tensorAverage (fun _ : Fin n => μ)
      (fun x => if f (fun i => (x i).1) = g (fun i => (x i).2.1) ∧
        g (fun i => (x i).2.1) = h (fun i => (x i).2.2) then 1 else 0) := by
  unfold booleanParadox threeParadox boolUnit
  simp only [cyclePolynomial_boolean]

private lemma cubeAverage_flip {n : ℕ} (i : Fin n) (f : BooleanCube n → ℝ) :
    cubeAverage (fun x => f (flipCube i x)) = cubeAverage f :=
  cubeAverage_equiv ((flipCube_involutive i).toPerm (flipCube i)) f

private lemma cubeAverage_conditioning {n : ℕ} (i : Fin n) (f : BooleanCube n → ℝ) :
    cubeAverage f = (cubeAverage (fun x => f (Function.update x i false)) +
      cubeAverage (fun x => f (Function.update x i true))) / 2 := by
  have he : (fun x => f (Function.update x i false) + f (Function.update x i true)) =
      (fun x => f x + f (flipCube i x)) := by
    funext x
    have hself : Function.update x i (x i) = x := Function.update_eq_self i x
    cases hx : x i
    · simp only [hx] at hself
      rw [hself]
      simp [flipCube, _root_.BooleanCube.flipCoord, hx]
    · simp only [hx] at hself
      rw [hself]
      simp [flipCube, _root_.BooleanCube.flipCoord, hx, add_comm]
  rw [← cubeAverage_add, he, cubeAverage_add, cubeAverage_flip]
  ring

private lemma cubeAverage_condition_le {n : ℕ} (i : Fin n) (f : BooleanCube n → ℝ)
    (hf : ∀ x, 0 ≤ f x) (b : Bool) :
    cubeAverage (fun x => f (Function.update x i b)) ≤ 2 * cubeAverage f := by
  have h := cubeAverage_conditioning i f
  have h0 := cubeAverage_nonneg (fun x => f (Function.update x i false)) (fun x => hf _)
  have h1 := cubeAverage_nonneg (fun x => f (Function.update x i true)) (fun x => hf _)
  cases b <;> linarith

private lemma cubeInfluence_condition {n : ℕ} (f : BooleanCube n → ℝ) (i j : Fin n) (b : Bool) (hij : i ≠ j) :
    cubeInfluence (fun x => f (Function.update x i b)) j ≤ 2 * cubeInfluence f j := by
  have he (x : BooleanCube n) :
      Function.update (flipCube j x) i b = flipCube j (Function.update x i b) := by
    unfold flipCube _root_.BooleanCube.flipCoord
    rw [Function.update_of_ne (Ne.symm hij)]
    exact Function.update_comm (Ne.symm hij) _ _ x
  simp only [cubeInfluence_as_average, cubeDifference]
  simp only [he]
  exact cubeAverage_condition_le i (fun x => ((f x - f (flipCube j x)) / 2) ^ 2)
    (fun x => sq_nonneg _) b

private lemma cubeInfluence_condition_self {n : ℕ} (f : BooleanCube n → ℝ) (i : Fin n) (b : Bool) :
    cubeInfluence (fun x => f (Function.update x i b)) i = 0 := by
  simp only [cubeInfluence_as_average, cubeDifference, flipCube, _root_.BooleanCube.flipCoord]
  simp [cubeAverage_const]

private lemma booleanInfluence_probability {n : ℕ} (f : BooleanCube n → Bool) (i : Fin n) :
    booleanInfluence f i = cubeProbability (fun x =>
      f (Function.update x i false) ≠ f (Function.update x i true)) / 4 := by
  classical
  simp only [booleanInfluence, cubeInfluence_as_average, cubeDifference]
  have he (x : BooleanCube n) : ((boolUnit (f x) - boolUnit (f (flipCube i x))) / 2) ^ 2 =
      (if f (Function.update x i false) ≠ f (Function.update x i true) then 1 else 0) / 4 := by
    have hself := Function.update_eq_self i x
    cases hx : x i
    · simp only [hx] at hself
      simp only [hself, flipCube, _root_.BooleanCube.flipCoord, hx, Bool.not_false]
      cases f x <;> cases f (Function.update x i true) <;> norm_num [boolUnit]
    · simp only [hx] at hself
      simp only [hself, flipCube, _root_.BooleanCube.flipCoord, hx, Bool.not_true]
      cases f x <;> cases f (Function.update x i false) <;> norm_num [boolUnit]
  simp only [he, cubeAverage_div_const]
  rw [cubeProbability_eq_average]

private lemma cube_two_point_reverse_event_signed {n : ℕ} (ρ : ℝ) (m : ℕ)
    (hρ : |ρ| ≤ 1 - 1 / (2 : ℝ) ^ m) (E H : BooleanCube n → Prop) [DecidablePred E] [DecidablePred H] :
    cubeProbability E ^ (2 ^ m) * cubeProbability H ^ (2 ^ m) ≤
      jointAverage ρ (fun x => if E x then 1 else 0) (fun y => if H y then 1 else 0) := by
  classical
  have hr0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ m := (abs_nonneg ρ).trans hρ
  have hr1 : |ρ| ≤ 1 := by
    have hh : 0 ≤ 1 / (2 : ℝ) ^ m := by positivity
    linarith
  have hc : |ρ| ≤ Real.sqrt (1 - 1 / (2 : ℝ) ^ m) * Real.sqrt (1 - 1 / (2 : ℝ) ^ m) := by
    rw [Real.mul_self_sqrt hr0]
    exact hρ
  have hh := cube_reverse_correlation m m n ρ hc hr1
    (fun x => if E x then 1 else 0) (fun y => if H y then 1 else 0)
    (fun x => by split_ifs <;> norm_num) (fun y => by split_ifs <;> norm_num)
  have hp (P : Prop) [Decidable P] : (if P then (1 : ℝ) else 0) ^ (2 ^ m) = if P then 1 else 0 := by
    split_ifs <;> simp
  simpa only [hp, cubeProbability_eq_average] using hh

private lemma triple_pair_event {n : ℕ} (μ : TripleVote → ℝ)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (i j : Fin 3) (E H : BooleanCube n → Prop) [DecidablePred E] [DecidablePred H] :
    tensorAverage (fun _ : Fin n => μ)
      (fun x => if E (fun a => tripleBool (x a) i) ∧ H (fun a => tripleBool (x a) j) then 1 else 0) =
    jointAverage (tripleCovariance μ i j) (fun x => if E x then 1 else 0) (fun x => if H x then 1 else 0) := by
  classical
  rw [← triple_pair_polynomial μ hsum hsym i j]
  congr 1
  funext x
  by_cases he : E (fun a => tripleBool (x a) i) <;> by_cases hh : H (fun a => tripleBool (x a) j) <;>
    simp [he, hh]

private lemma triple_pair_event_lower {n : ℕ} (μ : TripleVote → ℝ) (α : ℝ)
    (_hα : 0 < α) (hμ : ∀ v, 0 ≤ μ v) (hsum : (∑ v, μ v) = 1)
    (hsym : ∀ v, μ (reverseTripleVote v) = μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (i j : Fin 3) (hij : i ≠ j) (m : ℕ) (hm : 1 / (2 : ℝ) ^ m ≤ 4 * α)
    (E H : BooleanCube n → Prop) [DecidablePred E] [DecidablePred H] :
    cubeProbability E ^ (2 ^ m) * cubeProbability H ^ (2 ^ m) ≤
      tensorAverage (fun _ : Fin n => μ)
        (fun x => if E (fun a => tripleBool (x a) i) ∧ H (fun a => tripleBool (x a) j) then 1 else 0) := by
  rw [triple_pair_event μ hsum hsym i j]
  apply cube_two_point_reverse_event_signed (m := m) (E := E) (H := H)
  exact (tripleCovariance_bound μ α hsum hμ hmin i j hij).trans (by linarith)

private lemma tensor_resampling {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (i : Fin n) (hsum : (∑ a, μ i a) = 1)
    (f : (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => ∑ a, μ i a * f (Function.update x i a)) = tensorAverage μ f := by
  classical
  obtain _ | n := n
  · exact Fin.elim0 i
  · have split (f : (Fin (n + 1) → A) → ℝ) :
        tensorAverage μ f = tensorAverage (fun j : Fin n => μ (i.succAbove j))
          (fun x => ∑ a, μ i a * f (i.insertNth a x)) := by
      unfold tensorAverage
      rw [← Equiv.sum_comp (i.insertNthEquiv (fun _ : Fin (n + 1) => A)), Fintype.sum_prod_type_right]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro a _
      change (∏ j, μ j ((i.insertNth a x : Fin (n + 1) → A) j)) * f (i.insertNth a x) = _
      rw [Fin.prod_univ_succAbove _ i]
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
      ring
    rw [split, split f]
    congr 1
    funext x
    simp only [Fin.update_insertNth]
    rw [← Finset.sum_mul, hsum, one_mul]

private lemma tensor_two_resampling {A : Type*} [Fintype A] {n : ℕ}
    (μ : Fin n → A → ℝ) (i j : Fin n) (hsum : ∀ k, (∑ a, μ k a) = 1)
    (f : (Fin n → A) → ℝ) :
    tensorAverage μ (fun x => ∑ a, μ i a * ∑ b, μ j b * f (Function.update (Function.update x i a) j b)) =
      tensorAverage μ f := by
  rw [tensor_resampling μ i (hsum i) (fun x => ∑ b, μ j b * f (Function.update x j b)),
    tensor_resampling μ j (hsum j)]

private lemma quantitative_two_pivots {n : ℕ} (μ : TripleVote → ℝ) (α ε : ℝ)
    (hα : 0 < α) (hε : 0 < ε) (hμ : ∀ v, 0 ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (_hlegal : ∀ v, ¬ legalTripleVote v → μ v = 0)
    (f g h : BooleanCube n → Bool) (i j : Fin n) (hij : i ≠ j)
    (m : ℕ) (hm : 1 / (2 : ℝ) ^ m ≤ 4 * α)
    (hi : ε ≤ booleanInfluence f i) (hj : ε ≤ booleanInfluence g j) :
    α ^ 2 * ε ^ (2 * 2 ^ m) ≤ booleanParadox μ f g h := by
  classical
  let E : BooleanCube n → Prop := fun x => f (Function.update x i false) ≠ f (Function.update x i true)
  let H : BooleanCube n → Prop := fun y => g (Function.update y j false) ≠ g (Function.update y j true)
  let bad : (Fin n → TripleVote) → ℝ := fun x => if f (fun a => (x a).1) = g (fun a => (x a).2.1) ∧
      g (fun a => (x a).2.1) = h (fun a => (x a).2.2) then 1 else 0
  let B : (Fin n → TripleVote) → Prop := fun x => E (fun a => (x a).1) ∧ H (fun a => (x a).2.1)
  have hE : ε ≤ cubeProbability E := by
    have he := booleanInfluence_probability f i
    change booleanInfluence f i = cubeProbability E / 4 at he
    nlinarith [cubeProbability_nonneg E]
  have hH : ε ≤ cubeProbability H := by
    have he := booleanInfluence_probability g j
    change booleanInfluence g j = cubeProbability H / 4 at he
    nlinarith [cubeProbability_nonneg H]
  have hinter := triple_pair_event_lower μ α hα hμ hsum hsym hmin 0 1 (by norm_num) m hm E H
  change cubeProbability E ^ (2 ^ m) * cubeProbability H ^ (2 ^ m) ≤
    tensorAverage (fun _ : Fin n => μ) (fun x => if B x then 1 else 0) at hinter
  have hp : ε ^ (2 * 2 ^ m) ≤ tensorAverage (fun _ : Fin n => μ) (fun x => if B x then 1 else 0) := by
    have hh := mul_le_mul (pow_le_pow_left₀ hε.le hE (2 ^ m)) (pow_le_pow_left₀ hε.le hH (2 ^ m))
      (pow_nonneg hε.le _) (pow_nonneg (cubeProbability_nonneg E) _)
    have he : ε ^ (2 ^ m) * ε ^ (2 ^ m) = ε ^ (2 * 2 ^ m) := by rw [← pow_add]; congr 1; omega
    rw [he] at hh
    exact hh.trans hinter
  have hbad0 : ∀ x, 0 ≤ bad x := by intro x; dsimp [bad]; split_ifs <;> norm_num
  have hlocal (x : Fin n → TripleVote) (hx : ∀ a, μ (x a) ≠ 0) :
      α ^ 2 * (if B x then 1 else 0) ≤
        ∑ a : TripleVote, μ a * ∑ b : TripleVote, μ b * bad (Function.update (Function.update x i a) j b) := by
    by_cases hBx : B x
    · rw [ite_eq_left hBx, mul_one]
      let X : BooleanCube n := fun l => (x l).1
      let Y : BooleanCube n := fun l => (x l).2.1
      let Z : BooleanCube n := Function.update (Function.update (fun l => (x l).2.2) i (!(Y i))) j (!(X j))
      obtain ⟨a, ha⟩ := bool_surjective_of_ne (fun a => f (Function.update X i a)) hBx.1 (h Z)
      obtain ⟨b, hb⟩ := bool_surjective_of_ne (fun b => g (Function.update Y j b)) hBx.2 (h Z)
      let A : TripleVote := (a, Y i, !(Y i))
      let C : TripleVote := (X j, b, !(X j))
      have hA : legalTripleVote A := validTriple_not_middle _ _
      have hC : legalTripleVote C := validTriple_not_left _ _
      have hX : (fun l => (Function.update (Function.update x i A) j C l).1) = Function.update X i a := by
        funext l
        by_cases hli : l = i
        · subst l
          simp [A, X, Function.update_of_ne hij]
        · by_cases hlj : l = j
          · subst l
            simp [C, X, Function.update_of_ne (Ne.symm hij)]
          · simp [A, C, X, Function.update_of_ne hli, Function.update_of_ne hlj]
      have hY : (fun l => (Function.update (Function.update x i A) j C l).2.1) = Function.update Y j b := by
        funext l
        by_cases hlj : l = j
        · subst l
          simp [C]
        · by_cases hli : l = i
          · subst l
            simp [A, Y, Function.update_of_ne hij]
          · simp [A, C, Y, Function.update_of_ne hli, Function.update_of_ne hlj]
      have hZ : (fun l => (Function.update (Function.update x i A) j C l).2.2) = Z := by
        funext l
        by_cases hlj : l = j
        · subst l
          simp [C, Z]
        · by_cases hli : l = i
          · subst l
            simp [A, Z, Function.update_of_ne hij]
          · simp [A, C, Z, Function.update_of_ne hli, Function.update_of_ne hlj]
      have hp : bad (Function.update (Function.update x i A) j C) = 1 := by
        unfold bad
        rw [hX, hY, hZ]
        simp [ha, hb]
      have hin : μ C ≤ ∑ b, μ b * bad (Function.update (Function.update x i A) j b) := by
        have hl := Finset.single_le_sum (f := fun b => μ b * bad (Function.update (Function.update x i A) j b))
          (fun b _ => mul_nonneg (hμ b) (hbad0 (Function.update (Function.update x i A) j b)))
          (Finset.mem_univ C)
        simpa only [hp, mul_one] using hl
      have hout : μ A * (∑ b, μ b * bad (Function.update (Function.update x i A) j b)) ≤
          ∑ a, μ a * ∑ b, μ b * bad (Function.update (Function.update x i a) j b) := by
        apply Finset.single_le_sum (f := fun a => μ a *
          ∑ b, μ b * bad (Function.update (Function.update x i a) j b)) _ (Finset.mem_univ A)
        intro a _
        exact mul_nonneg (hμ a) (Finset.sum_nonneg (fun b _ => mul_nonneg (hμ b) (hbad0 _)))
      have hmass : α ^ 2 ≤ μ A * μ C := by
        simpa only [pow_two] using mul_le_mul (hmin A hA) (hmin C hC) hα.le (hμ A)
      exact hmass.trans ((mul_le_mul_of_nonneg_left hin (hμ A)).trans hout)
    · rw [ite_eq_right hBx, mul_zero]
      exact Finset.sum_nonneg (fun a _ => mul_nonneg (hμ a)
        (Finset.sum_nonneg (fun b _ => mul_nonneg (hμ b) (hbad0 _))))
  have hh := tensorAverage_mono_on_support (fun _ : Fin n => μ) (fun _ => hμ) _ _ hlocal
  rw [tensorAverage_const_mul, tensor_two_resampling _ i j (fun _ => hsum)] at hh
  have hp' := mul_le_mul_of_nonneg_left hp (sq_nonneg α)
  apply hp'.trans
  rw [booleanParadox_indicator]
  exact hh

private lemma three_influence_dichotomy {n : ℕ} (a b c : Fin n → ℝ) (τ : ℝ) :
    (∃ i j, i ≠ j ∧
      ((τ ≤ a i ∧ τ ≤ b j) ∨ (τ ≤ b i ∧ τ ≤ c j) ∨ (τ ≤ c i ∧ τ ≤ a j))) ∨
    (∃ i, ∀ j, j ≠ i → a j < τ ∧ b j < τ ∧ c j < τ) ∨
    ((∀ i, a i < τ) ∧ (∀ i, b i < τ)) ∨
    ((∀ i, b i < τ) ∧ (∀ i, c i < τ)) ∨
    ((∀ i, c i < τ) ∧ (∀ i, a i < τ)) := by
  classical
  by_cases hp : ∃ i j, i ≠ j ∧
      ((τ ≤ a i ∧ τ ≤ b j) ∨ (τ ≤ b i ∧ τ ≤ c j) ∨ (τ ≤ c i ∧ τ ≤ a j))
  · exact Or.inl hp
  · right
    have hab : ∀ i j, τ ≤ a i → τ ≤ b j → i = j := by
      intro i j hi hj
      by_contra hn
      exact hp ⟨i, j, hn, Or.inl ⟨hi, hj⟩⟩
    have hbc : ∀ i j, τ ≤ b i → τ ≤ c j → i = j := by
      intro i j hi hj
      by_contra hn
      exact hp ⟨i, j, hn, Or.inr (Or.inl ⟨hi, hj⟩)⟩
    have hca : ∀ i j, τ ≤ c i → τ ≤ a j → i = j := by
      intro i j hi hj
      by_contra hn
      exact hp ⟨i, j, hn, Or.inr (Or.inr ⟨hi, hj⟩)⟩
    by_cases ha : ∃ i, τ ≤ a i
    · obtain ⟨i, hi⟩ := ha
      by_cases hb : ∃ j, τ ≤ b j
      · obtain ⟨j, hj⟩ := hb
        have hij := hab i j hi hj
        subst j
        refine Or.inl ⟨i, ?_⟩
        intro j hji
        refine ⟨?_, ?_, ?_⟩
        · exact lt_of_not_ge (fun hj' => hji (hab j i hj' hj))
        · exact lt_of_not_ge (fun hj' => hji (hab i j hi hj').symm)
        · exact lt_of_not_ge (fun hj' => hji (hca j i hj' hi))
      · by_cases hc : ∃ j, τ ≤ c j
        · obtain ⟨j, hj⟩ := hc
          have hji := hca j i hj hi
          subst j
          refine Or.inl ⟨i, ?_⟩
          intro j hji
          refine ⟨?_, ?_, ?_⟩
          · exact lt_of_not_ge (fun hj' => hji (hca i j hj hj').symm)
          · exact lt_of_not_ge (fun hj' => hb ⟨j, hj'⟩)
          · exact lt_of_not_ge (fun hj' => hji (hca j i hj' hi))
        · exact Or.inr (Or.inr (Or.inl ⟨fun i => lt_of_not_ge (fun hi => hb ⟨i, hi⟩),
            fun i => lt_of_not_ge (fun hi => hc ⟨i, hi⟩)⟩))
    · by_cases hb : ∃ i, τ ≤ b i
      · obtain ⟨i, hi⟩ := hb
        by_cases hc : ∃ j, τ ≤ c j
        · obtain ⟨j, hj⟩ := hc
          have hij := hbc i j hi hj
          subst j
          refine Or.inl ⟨i, ?_⟩
          intro j hji
          refine ⟨?_, ?_, ?_⟩
          · exact lt_of_not_ge (fun hj' => ha ⟨j, hj'⟩)
          · exact lt_of_not_ge (fun hj' => hji (hbc j i hj' hj))
          · exact lt_of_not_ge (fun hj' => hji (hbc i j hi hj').symm)
        · exact Or.inr (Or.inr (Or.inr ⟨fun i => lt_of_not_ge (fun hi => hc ⟨i, hi⟩),
            fun i => lt_of_not_ge (fun hi => ha ⟨i, hi⟩)⟩))
      · exact Or.inr (Or.inl ⟨fun i => lt_of_not_ge (fun hi => ha ⟨i, hi⟩),
          fun i => lt_of_not_ge (fun hi => hb ⟨i, hi⟩)⟩)

private def rotateTripleVote (v : TripleVote) : TripleVote := (v.2.2, v.1, v.2.1)

private def tripleRotationEquiv : TripleVote ≃ TripleVote where
  toFun := rotateTripleVote
  invFun := fun v => (v.2.1, v.2.2, v.1)
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

private lemma rotateTripleVote_legal (v : TripleVote) : legalTripleVote (rotateTripleVote v) ↔ legalTripleVote v := by
  exact validTriple_rotate

private lemma rotated_weights_sum (μ : TripleVote → ℝ) (hsum : (∑ v, μ v) = 1) :
    (∑ v, μ (rotateTripleVote v)) = 1 := by
  change (∑ v, μ (tripleRotationEquiv v)) = 1
  rw [Equiv.sum_comp tripleRotationEquiv μ]
  exact hsum

private lemma rotated_weights_symm (μ : TripleVote → ℝ) (hsym : ∀ v, μ (reverseTripleVote v) = μ v) :
    ∀ v, μ (rotateTripleVote (reverseTripleVote v)) = μ (rotateTripleVote v) := by
  intro v
  exact hsym (rotateTripleVote v)

private lemma booleanParadox_rotate {n : ℕ} (μ : TripleVote → ℝ) (f g h : BooleanCube n → Bool) :
    booleanParadox (fun v => μ (rotateTripleVote v)) g h f = booleanParadox μ f g h := by
  classical
  unfold booleanParadox threeParadox
  have he := tensorAverage_equiv (fun _ : Fin n => fun v => μ (rotateTripleVote v)) tripleRotationEquiv
    (fun x => cyclePolynomial (boolUnit (f (fun i => (x i).1)))
      (boolUnit (g (fun i => (x i).2.1))) (boolUnit (h (fun i => (x i).2.2))))
  have hμ : (fun i v => μ (rotateTripleVote (tripleRotationEquiv.symm v))) = (fun _ : Fin n => μ) := rfl
  rw [hμ] at he
  rw [← he]
  congr 1
  funext x
  have hr (v : TripleVote) : tripleRotationEquiv v = (v.2.2, v.1, v.2.1) := rfl
  simp only [hr]
  unfold cyclePolynomial
  change boolUnit (g (fun i => (x i).1)) * boolUnit (h (fun i => (x i).2.1)) * boolUnit (f (fun i => (x i).2.2)) +
    (1 - boolUnit (g (fun i => (x i).1))) * (1 - boolUnit (h (fun i => (x i).2.1))) *
      (1 - boolUnit (f (fun i => (x i).2.2))) = _
  ring

private lemma cubeDistance_nonneg {n : ℕ} (f g : BooleanCube n → Bool) : 0 ≤ cubeDistance f g :=
  cubeProbability_nonneg _

private lemma triple_degenerate_approximation {n : ℕ} (f g h : BooleanCube n → Bool) (ε : ℝ)
    (hab : cubeAverage (fun x => boolUnit (f x)) < ε ∧
      1 - ε < cubeAverage (fun x => boolUnit (g x))) :
    ∃ F G H : BooleanCube n → Bool, TripleRuleTransitive F G H ∧
      cubeDistance f F + cubeDistance g G + cubeDistance h H < 2 * ε := by
  refine ⟨fun _ => false, fun _ => true, h, ?_, ?_⟩
  · intro x y z hv he
    exact Bool.false_ne_true he.1
  · rw [cubeDistance_zero, cubeDistance_one, cubeDistance_self]
    linarith

private lemma triple_degenerate_approximation_reverse {n : ℕ} (f g h : BooleanCube n → Bool) (ε : ℝ)
    (hab : cubeAverage (fun x => boolUnit (g x)) < ε ∧
      1 - ε < cubeAverage (fun x => boolUnit (f x))) :
    ∃ F G H : BooleanCube n → Bool, TripleRuleTransitive F G H ∧
      cubeDistance f F + cubeDistance g G + cubeDistance h H < 2 * ε := by
  obtain ⟨G, F, H, ht, hd⟩ := triple_degenerate_approximation g f h ε hab
  exact ⟨F, G, H, ht.swap, by linarith⟩

private lemma low_two_boolean_alternative {n : ℕ} (μ : TripleVote → ℝ) (α ε τ t γ B : ℝ) (m d : ℕ)
    (hα : 0 < α) (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B)
    (hm : 1 - 2 * α ≤ 1 - 1 / (2 : ℝ) ^ m)
    (hη : Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ ε / 2)
    (herr : 3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) +
      9 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ (ε / 2) ^ (3 * 2 ^ m) / 2)
    (f g h : BooleanCube n → Bool)
    (hτg : ∀ i, booleanInfluence g i ≤ τ) (hτh : ∀ i, booleanInfluence h i ≤ τ) :
    (ε / 2) ^ (3 * 2 ^ m) / 2 ≤ booleanParadox μ f g h ∨
      ∃ F G H : BooleanCube n → Bool, TripleRuleTransitive F G H ∧
        cubeDistance f F + cubeDistance g G + cubeDistance h H < 2 * ε := by
  classical
  by_cases hab : ¬ (cubeAverage (fun x => boolUnit (f x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (g x))) ∧
      ¬ (cubeAverage (fun x => boolUnit (g x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (f x)))
  · by_cases hbc : ¬ (cubeAverage (fun x => boolUnit (g x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (h x))) ∧
        ¬ (cubeAverage (fun x => boolUnit (h x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (g x)))
    · by_cases hca : ¬ (cubeAverage (fun x => boolUnit (h x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (f x))) ∧
          ¬ (cubeAverage (fun x => boolUnit (f x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (h x)))
      · left
        have hlow := low_two_rules_bound μ α hα hμ hmin hsum hsym
          (fun x => boolUnit (f x)) (fun x => boolUnit (g x)) (fun x => boolUnit (h x))
          (fun x => boolUnit_mem _) (fun x => boolUnit_mem _) (fun x => boolUnit_mem _)
          ε τ t γ B m d hε hε1 hτg hτh ht0 ht1 hγ hB hderiv hm hab hbc hca hη
        change (ε / 2) ^ (3 * 2 ^ m) ≤ booleanParadox μ f g h +
          3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) +
          9 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
            (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) at hlow
        linarith
      · right
        have hc : (cubeAverage (fun x => boolUnit (h x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (f x))) ∨
          (cubeAverage (fun x => boolUnit (f x)) < ε ∧
           1 - ε < cubeAverage (fun x => boolUnit (h x))) :=
          (not_and_or.mp hca).imp not_not.mp not_not.mp
        rcases hc with hc | hc
        · obtain ⟨H, F, G, ht, hd⟩ := triple_degenerate_approximation h f g ε hc
          exact ⟨F, G, H, ht.rotate, by linarith⟩
        · obtain ⟨H, F, G, ht, hd⟩ := triple_degenerate_approximation_reverse h f g ε hc
          exact ⟨F, G, H, ht.rotate, by linarith⟩
    · right
      have hc : (cubeAverage (fun x => boolUnit (g x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (h x))) ∨
        (cubeAverage (fun x => boolUnit (h x)) < ε ∧
         1 - ε < cubeAverage (fun x => boolUnit (g x))) :=
        (not_and_or.mp hbc).imp not_not.mp not_not.mp
      rcases hc with hc | hc
      · obtain ⟨G, H, F, ht, hd⟩ := triple_degenerate_approximation g h f ε hc
        exact ⟨F, G, H, ht.rotate.rotate, by linarith⟩
      · obtain ⟨G, H, F, ht, hd⟩ := triple_degenerate_approximation_reverse g h f ε hc
        exact ⟨F, G, H, ht.rotate.rotate, by linarith⟩
  · right
    have hc : (cubeAverage (fun x => boolUnit (f x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (g x))) ∨
      (cubeAverage (fun x => boolUnit (g x)) < ε ∧
       1 - ε < cubeAverage (fun x => boolUnit (f x))) :=
      (not_and_or.mp hab).imp not_not.mp not_not.mp
    rcases hc with hc | hc
    · exact triple_degenerate_approximation f g h ε hc
    · exact triple_degenerate_approximation_reverse f g h ε hc

private lemma cubeDistance_decompose {n : ℕ} (f g : BooleanCube n → Bool) (i : Fin n) :
    cubeDistance f g =
      (cubeDistance (fun x => f (Function.update x i false)) (fun x => g (Function.update x i false)) +
        cubeDistance (fun x => f (Function.update x i true)) (fun x => g (Function.update x i true))) / 2 := by
  classical
  unfold cubeDistance
  rw [cubeProbability_eq_average, cubeProbability_eq_average, cubeProbability_eq_average]
  exact cubeAverage_conditioning i _

private lemma booleanParadox_condition_lower {n : ℕ} (μ : TripleVote → ℝ) (α : ℝ)
    (_hα : 0 ≤ α) (hμ : ∀ v, 0 ≤ μ v) (hsum : (∑ v, μ v) = 1)
    (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (f g h : BooleanCube n → Bool) (i : Fin n) (v : TripleVote) (hv : legalTripleVote v) :
    α * booleanParadox μ (fun x => f (Function.update x i v.1))
      (fun x => g (Function.update x i v.2.1)) (fun x => h (Function.update x i v.2.2)) ≤
      booleanParadox μ f g h := by
  classical
  rw [booleanParadox_indicator, booleanParadox_indicator]
  let b : (Fin n → TripleVote) → ℝ := fun x => if f (fun a => (x a).1) = g (fun a => (x a).2.1) ∧
    g (fun a => (x a).2.1) = h (fun a => (x a).2.2) then 1 else 0
  have hproj (x : Fin n → TripleVote) :
      (if f (Function.update (fun a => (x a).1) i v.1) =
        g (Function.update (fun a => (x a).2.1) i v.2.1) ∧
        g (Function.update (fun a => (x a).2.1) i v.2.1) =
        h (Function.update (fun a => (x a).2.2) i v.2.2) then (1 : ℝ) else 0) =
          b (Function.update x i v) := by
    have hp (p : TripleVote → Bool) : (fun a => p (Function.update x i v a)) =
        Function.update (fun a => p (x a)) i (p v) := by
      funext a
      by_cases ha : a = i
      · subst a
        simp
      · simp [Function.update_of_ne ha]
    dsimp [b]
    rw [hp Prod.fst, hp (fun v => v.2.1), hp (fun v => v.2.2)]
  change α * tensorAverage (fun _ : Fin n => μ)
    (fun x => if f (Function.update (fun a => (x a).1) i v.1) =
      g (Function.update (fun a => (x a).2.1) i v.2.1) ∧
      g (Function.update (fun a => (x a).2.1) i v.2.1) =
      h (Function.update (fun a => (x a).2.2) i v.2.2) then 1 else 0) ≤
    tensorAverage (fun _ : Fin n => μ) b
  simp only [hproj]
  rw [← tensorAverage_const_mul, ← tensor_resampling (fun _ : Fin n => μ) i hsum b]
  apply tensorAverage_mono _ (fun _ => hμ)
  intro x
  have hn (u : TripleVote) : 0 ≤ b (Function.update x i u) := by dsimp [b]; split_ifs <;> norm_num
  have h1 := mul_le_mul_of_nonneg_right (hmin v hv) (hn v)
  have h2 := Finset.single_le_sum (f := fun u => μ u * b (Function.update x i u))
    (fun u _ => mul_nonneg (hμ u) (hn u)) (Finset.mem_univ v)
  exact h1.trans h2

private noncomputable def roundSlices {n : ℕ} (f : BooleanCube n → Bool) (i : Fin n)
    (ε : ℝ) (x : BooleanCube n) : Bool :=
  if cubeDistance (fun y => f (Function.update y i (x i))) (fun _ => false) ≤ ε then false
  else if cubeDistance (fun y => f (Function.update y i (x i))) (fun _ => true) ≤ ε then true
  else f x

private lemma roundSlices_close_constant {n : ℕ} (f : BooleanCube n → Bool) (i : Fin n) (ε : ℝ)
    (hε : ε < 1 / 2) (b u : Bool)
    (hclose : cubeDistance (fun y => f (Function.update y i b)) (fun _ => u) ≤ ε) :
    ∀ x, x i = b → roundSlices f i ε x = u := by
  classical
  intro x hx
  unfold roundSlices
  rw [hx]
  cases u
  · rw [ite_eq_left hclose]
  · have hn : ¬ cubeDistance (fun y => f (Function.update y i b)) (fun _ => false) ≤ ε := by
      intro hh
      rw [cubeDistance_zero] at hh
      rw [cubeDistance_one] at hclose
      linarith
    rw [ite_eq_right hn, ite_eq_left hclose]

private lemma roundSlices_distance {n : ℕ} (f : BooleanCube n → Bool) (i : Fin n) (ε : ℝ)
    (hε : 0 ≤ ε) : cubeDistance f (roundSlices f i ε) ≤ ε := by
  classical
  have hb (b : Bool) : cubeDistance (fun x => f (Function.update x i b))
      (fun x => roundSlices f i ε (Function.update x i b)) ≤ ε := by
    by_cases h0 : cubeDistance (fun y => f (Function.update y i b)) (fun _ => false) ≤ ε
    · have he : (fun x => roundSlices f i ε (Function.update x i b)) = fun _ => false := by
        funext x
        simp [roundSlices, h0]
      rw [he]
      exact h0
    · by_cases h1 : cubeDistance (fun y => f (Function.update y i b)) (fun _ => true) ≤ ε
      · have he : (fun x => roundSlices f i ε (Function.update x i b)) = fun _ => true := by
          funext x
          simp [roundSlices, h0, h1]
        rw [he]
        exact h1
      · have he : (fun x => roundSlices f i ε (Function.update x i b)) =
            fun x => f (Function.update x i b) := by
          funext x
          simp [roundSlices, h0, h1]
        rw [he, cubeDistance_self]
        exact hε
  rw [cubeDistance_decompose f _ i]
  linarith [hb false, hb true]

private lemma roundSlices_transitive {n : ℕ} (f g h : BooleanCube n → Bool) (i : Fin n) (ε : ℝ)
    (hε : ε < 1 / 2)
    (hclose : ∀ v : TripleVote, legalTripleVote v →
      (∃ u, cubeDistance (fun x => f (Function.update x i v.1)) (fun _ => u) ≤ ε ∧
        cubeDistance (fun x => g (Function.update x i v.2.1)) (fun _ => !u) ≤ ε) ∨
      (∃ u, cubeDistance (fun x => g (Function.update x i v.2.1)) (fun _ => u) ≤ ε ∧
        cubeDistance (fun x => h (Function.update x i v.2.2)) (fun _ => !u) ≤ ε) ∨
      (∃ u, cubeDistance (fun x => h (Function.update x i v.2.2)) (fun _ => u) ≤ ε ∧
        cubeDistance (fun x => f (Function.update x i v.1)) (fun _ => !u) ≤ ε)) :
    TripleRuleTransitive (roundSlices f i ε) (roundSlices g i ε) (roundSlices h i ε) := by
  intro x y z hv
  have hl : legalTripleVote (x i, y i, z i) := hv i
  rcases hclose (x i, y i, z i) hl with ⟨u, hf, hg⟩ | ⟨u, hg, hh⟩ | ⟨u, hh, hf⟩
  · have he1 := roundSlices_close_constant f i ε hε (x i) u hf x rfl
    have he2 := roundSlices_close_constant g i ε hε (y i) (!u) hg y rfl
    intro he
    have hn : u ≠ !u := by cases u <;> simp
    exact hn (he1.symm.trans (he.1.trans he2))
  · have he1 := roundSlices_close_constant g i ε hε (y i) u hg y rfl
    have he2 := roundSlices_close_constant h i ε hε (z i) (!u) hh z rfl
    intro he
    have hn : u ≠ !u := by cases u <;> simp
    exact hn (he1.symm.trans (he.2.trans he2))
  · have he1 := roundSlices_close_constant h i ε hε (z i) u hh z rfl
    have he2 := roundSlices_close_constant f i ε hε (x i) (!u) hf x rfl
    intro he
    have hn : u ≠ !u := by cases u <;> simp
    exact hn (he1.symm.trans ((he.1.trans he.2).symm.trans he2))

private lemma opposite_means_to_distance {n : ℕ} (f g : BooleanCube n → Bool) (ε : ℝ)
    (h : (cubeAverage (fun x => boolUnit (f x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (g x))) ∨
      (cubeAverage (fun x => boolUnit (g x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (f x)))) :
    ∃ u : Bool, cubeDistance f (fun _ => u) ≤ ε ∧ cubeDistance g (fun _ => !u) ≤ ε := by
  rcases h with h | h
  · refine ⟨false, ?_, ?_⟩
    · rw [cubeDistance_zero]
      exact h.1.le
    · change cubeDistance g (fun _ => true) ≤ ε
      rw [cubeDistance_one]
      linarith
  · refine ⟨true, ?_, ?_⟩
    · rw [cubeDistance_one]
      linarith
    · change cubeDistance g (fun _ => false) ≤ ε
      rw [cubeDistance_zero]
      exact h.1.le

private lemma low_two_small_paradox_constants {n : ℕ} (μ : TripleVote → ℝ) (α ε τ t γ B : ℝ) (m d : ℕ)
    (hα : 0 < α) (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B)
    (hm : 1 - 2 * α ≤ 1 - 1 / (2 : ℝ) ^ m)
    (hη : Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ ε / 2)
    (herr : 3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) +
      9 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ (ε / 2) ^ (3 * 2 ^ m) / 2)
    (f g h : BooleanCube n → Bool)
    (hτg : ∀ i, booleanInfluence g i ≤ τ) (hτh : ∀ i, booleanInfluence h i ≤ τ)
    (hp : booleanParadox μ f g h < (ε / 2) ^ (3 * 2 ^ m) / 2) :
    (∃ u, cubeDistance f (fun _ => u) ≤ ε ∧ cubeDistance g (fun _ => !u) ≤ ε) ∨
    (∃ u, cubeDistance g (fun _ => u) ≤ ε ∧ cubeDistance h (fun _ => !u) ≤ ε) ∨
    (∃ u, cubeDistance h (fun _ => u) ≤ ε ∧ cubeDistance f (fun _ => !u) ≤ ε) := by
  classical
  have hn : ¬ ((¬ (cubeAverage (fun x => boolUnit (f x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (g x))) ∧
      ¬ (cubeAverage (fun x => boolUnit (g x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (f x)))) ∧
    (¬ (cubeAverage (fun x => boolUnit (g x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (h x))) ∧
      ¬ (cubeAverage (fun x => boolUnit (h x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (g x)))) ∧
    (¬ (cubeAverage (fun x => boolUnit (h x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (f x))) ∧
      ¬ (cubeAverage (fun x => boolUnit (f x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (h x))))) := by
    rintro ⟨hab, hbc, hca⟩
    have hlow := low_two_rules_bound μ α hα hμ hmin hsum hsym
      (fun x => boolUnit (f x)) (fun x => boolUnit (g x)) (fun x => boolUnit (h x))
      (fun x => boolUnit_mem _) (fun x => boolUnit_mem _) (fun x => boolUnit_mem _)
      ε τ t γ B m d hε hε1 hτg hτh ht0 ht1 hγ hB hderiv hm hab hbc hca hη
    change (ε / 2) ^ (3 * 2 ^ m) ≤ booleanParadox μ f g h +
      3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) +
      9 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) at hlow
    linarith
  by_cases hfg : (cubeAverage (fun x => boolUnit (f x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (g x))) ∨
      (cubeAverage (fun x => boolUnit (g x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (f x)))
  · exact Or.inl (opposite_means_to_distance f g ε hfg)
  · by_cases hgh : (cubeAverage (fun x => boolUnit (g x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (h x))) ∨
        (cubeAverage (fun x => boolUnit (h x)) < ε ∧ 1 - ε < cubeAverage (fun x => boolUnit (g x)))
    · exact Or.inr (Or.inl (opposite_means_to_distance g h ε hgh))
    · apply Or.inr ∘ Or.inr
      apply opposite_means_to_distance h f ε
      by_contra hhf
      exact hn ⟨⟨fun h => hfg (Or.inl h), fun h => hfg (Or.inr h)⟩,
        ⟨fun h => hgh (Or.inl h), fun h => hgh (Or.inr h)⟩,
        ⟨fun h => hhf (Or.inl h), fun h => hhf (Or.inr h)⟩⟩

private lemma single_influential_approximation {n : ℕ} (μ : TripleVote → ℝ) (α ε τ t γ B : ℝ) (m d : ℕ)
    (hα : 0 < α) (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (hε : 0 < ε) (hε1 : ε < 1 / 2)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B)
    (hm : 1 - 2 * α ≤ 1 - 1 / (2 : ℝ) ^ m)
    (hη : Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ ε / 2)
    (herr : 3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) +
      9 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ (ε / 2) ^ (3 * 2 ^ m) / 2)
    (f g h : BooleanCube n → Bool) (i : Fin n) (hτ0 : 0 ≤ τ)
    (hτg : ∀ j, j ≠ i → booleanInfluence g j ≤ τ / 2)
    (hτh : ∀ j, j ≠ i → booleanInfluence h j ≤ τ / 2)
    (hp : booleanParadox μ f g h < α * ((ε / 2) ^ (3 * 2 ^ m) / 2)) :
    ∃ F G H : BooleanCube n → Bool, TripleRuleTransitive F G H ∧
      cubeDistance f F + cubeDistance g G + cubeDistance h H ≤ 3 * ε := by
  have hcl : ∀ v : TripleVote, legalTripleVote v →
      (∃ u, cubeDistance (fun x => f (Function.update x i v.1)) (fun _ => u) ≤ ε ∧
        cubeDistance (fun x => g (Function.update x i v.2.1)) (fun _ => !u) ≤ ε) ∨
      (∃ u, cubeDistance (fun x => g (Function.update x i v.2.1)) (fun _ => u) ≤ ε ∧
        cubeDistance (fun x => h (Function.update x i v.2.2)) (fun _ => !u) ≤ ε) ∨
      (∃ u, cubeDistance (fun x => h (Function.update x i v.2.2)) (fun _ => u) ≤ ε ∧
        cubeDistance (fun x => f (Function.update x i v.1)) (fun _ => !u) ≤ ε) := by
    intro v hv
    have hpv : booleanParadox μ (fun x => f (Function.update x i v.1))
        (fun x => g (Function.update x i v.2.1)) (fun x => h (Function.update x i v.2.2)) <
          (ε / 2) ^ (3 * 2 ^ m) / 2 := by
      have hh := booleanParadox_condition_lower μ α hα.le hμ hsum hmin f g h i v hv
      exact (mul_lt_mul_iff_right₀ hα).mp (hh.trans_lt hp)
    have hg' : ∀ j, booleanInfluence (fun x => g (Function.update x i v.2.1)) j ≤ τ := by
      intro j
      by_cases hji : j = i
      · subst j
        change cubeInfluence (fun x => boolUnit (g (Function.update x i v.2.1))) i ≤ τ
        rw [cubeInfluence_condition_self (fun x => boolUnit (g x)) i v.2.1]
        exact hτ0
      · have hi' := cubeInfluence_condition (fun x => boolUnit (g x)) i j v.2.1 (Ne.symm hji)
        change booleanInfluence (fun x => g (Function.update x i v.2.1)) j ≤ 2 * booleanInfluence g j at hi'
        linarith [hτg j hji]
    have hh' : ∀ j, booleanInfluence (fun x => h (Function.update x i v.2.2)) j ≤ τ := by
      intro j
      by_cases hji : j = i
      · subst j
        change cubeInfluence (fun x => boolUnit (h (Function.update x i v.2.2))) i ≤ τ
        rw [cubeInfluence_condition_self (fun x => boolUnit (h x)) i v.2.2]
        exact hτ0
      · have hi' := cubeInfluence_condition (fun x => boolUnit (h x)) i j v.2.2 (Ne.symm hji)
        change booleanInfluence (fun x => h (Function.update x i v.2.2)) j ≤ 2 * booleanInfluence h j at hi'
        linarith [hτh j hji]
    exact low_two_small_paradox_constants μ α ε τ t γ B m d hα hμ hmin hsum hsym hε hε1 ht0 ht1 hγ hB
      hderiv hm hη herr _ _ _ hg' hh' hpv
  refine ⟨roundSlices f i ε, roundSlices g i ε, roundSlices h i ε,
    roundSlices_transitive f g h i ε hε1 hcl, ?_⟩
  linarith [roundSlices_distance f i ε hε.le, roundSlices_distance g i ε hε.le,
    roundSlices_distance h i ε hε.le]

private lemma three_boolean_stability_parameters {n : ℕ} (μ : TripleVote → ℝ) (α ε τ t γ B : ℝ) (m d : ℕ)
    (hα : 0 < α) (hμ : ∀ v, 0 ≤ μ v) (hmin : ∀ v, legalTripleVote v → α ≤ μ v)
    (hlegal : ∀ v, ¬ legalTripleVote v → μ v = 0)
    (hsum : (∑ v, μ v) = 1) (hsym : ∀ v, μ (reverseTripleVote v) = μ v)
    (hε : 0 < ε) (hε1 : ε < 1 / 2) (hτ : 0 < τ)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (hγ : 0 < γ) (hB : 0 ≤ B)
    (hderiv : ∀ x, |iteratedDeriv 3 smoothPenalty x| ≤ B)
    (hm : 1 - 2 * α ≤ 1 - 1 / (2 : ℝ) ^ m)
    (hη : Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
      (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ ε / 2)
    (herr : 3 * ((1 - t) / (2 * α) + (t ^ d) ^ 2) +
      9 * Real.sqrt (2 * (t ^ d) ^ 2 + 2 * γ ^ 2 +
        (2 * B / γ) * (3 : ℝ) ^ d * (d : ℝ) * Real.sqrt τ) ≤ (ε / 2) ^ (3 * 2 ^ m) / 2)
    (f g h : BooleanCube n → Bool)
    (hp : booleanParadox μ f g h < min (α ^ 2 * (τ / 2) ^ (2 * 2 ^ m))
      (α * ((ε / 2) ^ (3 * 2 ^ m) / 2))) :
    ∃ F G H : BooleanCube n → Bool, TripleRuleTransitive F G H ∧
      cubeDistance f F + cubeDistance g G + cubeDistance h H ≤ 3 * ε := by
  classical
  have hα1 := triple_minimum_le μ α hsum hμ hmin
  have hpow0 : 0 ≤ (ε / 2) ^ (3 * 2 ^ m) / 2 := by positivity
  have hpleft := hp.trans_le (min_le_left _ _)
  have hpright := hp.trans_le (min_le_right _ _)
  have hpsmall : booleanParadox μ f g h < (ε / 2) ^ (3 * 2 ^ m) / 2 :=
    hpright.trans_le (mul_le_of_le_one_left hpow0 (by linarith))
  have hhalf : 0 < τ / 2 := by linarith
  have hm' : 1 / (2 : ℝ) ^ m ≤ 4 * α := by linarith
  let μ1 : TripleVote → ℝ := fun v => μ (rotateTripleVote v)
  let μ2 : TripleVote → ℝ := fun v => μ1 (rotateTripleVote v)
  have hμ1 : ∀ v, 0 ≤ μ1 v := fun v => hμ _
  have hμ2 : ∀ v, 0 ≤ μ2 v := fun v => hμ1 _
  have hmin1 : ∀ v, legalTripleVote v → α ≤ μ1 v :=
    fun v hv => hmin _ ((rotateTripleVote_legal v).mpr hv)
  have hmin2 : ∀ v, legalTripleVote v → α ≤ μ2 v :=
    fun v hv => hmin1 _ ((rotateTripleVote_legal v).mpr hv)
  have hleg1 : ∀ v, ¬ legalTripleVote v → μ1 v = 0 :=
    fun v hv => hlegal _ (fun hh => hv ((rotateTripleVote_legal v).mp hh))
  have hleg2 : ∀ v, ¬ legalTripleVote v → μ2 v = 0 :=
    fun v hv => hleg1 _ (fun hh => hv ((rotateTripleVote_legal v).mp hh))
  have hsum1 := rotated_weights_sum μ hsum
  have hsum2 := rotated_weights_sum μ1 hsum1
  have hsym1 := rotated_weights_symm μ hsym
  have hsym2 := rotated_weights_symm μ1 hsym1
  have hp1 : booleanParadox μ1 g h f = booleanParadox μ f g h := booleanParadox_rotate μ f g h
  have hp2 : booleanParadox μ2 h f g = booleanParadox μ f g h :=
    (booleanParadox_rotate μ1 g h f).trans hp1
  rcases three_influence_dichotomy (booleanInfluence f) (booleanInfluence g) (booleanInfluence h) (τ / 2) with
    htwo | hone | hfg | hgh | hhf
  · obtain ⟨i, j, hij, htwo⟩ := htwo
    rcases htwo with hfg | hgh | hhf
    · have hb := quantitative_two_pivots μ α (τ / 2) hα hhalf hμ hsum hsym hmin hlegal
        f g h i j hij m hm' hfg.1 hfg.2
      exact False.elim (not_lt_of_ge hb hpleft)
    · have hb := quantitative_two_pivots μ1 α (τ / 2) hα hhalf hμ1 hsum1 hsym1 hmin1 hleg1
        g h f i j hij m hm' hgh.1 hgh.2
      rw [hp1] at hb
      exact False.elim (not_lt_of_ge hb hpleft)
    · have hb := quantitative_two_pivots μ2 α (τ / 2) hα hhalf hμ2 hsum2 hsym2 hmin2 hleg2
        h f g i j hij m hm' hhf.1 hhf.2
      rw [hp2] at hb
      exact False.elim (not_lt_of_ge hb hpleft)
  · obtain ⟨i, hi⟩ := hone
    exact single_influential_approximation μ α ε τ t γ B m d hα hμ hmin hsum hsym hε hε1 ht0 ht1 hγ hB
      hderiv hm hη herr f g h i hτ.le (fun j hj => (hi j hj).2.1.le)
      (fun j hj => (hi j hj).2.2.le) hpright
  · have hlow := low_two_boolean_alternative μ2 α ε τ t γ B m d hα hμ2 hmin2 hsum2 hsym2 hε hε1
      ht0 ht1 hγ hB hderiv hm hη herr h f g
      (fun i => (hfg.1 i).le.trans (by linarith)) (fun i => (hfg.2 i).le.trans (by linarith))
    rcases hlow with hbad | ⟨H, F, G, ht, hd⟩
    · rw [hp2] at hbad
      exact False.elim (not_lt_of_ge hbad hpsmall)
    · exact ⟨F, G, H, ht.rotate, by linarith⟩
  · have hlow := low_two_boolean_alternative μ α ε τ t γ B m d hα hμ hmin hsum hsym hε hε1
      ht0 ht1 hγ hB hderiv hm hη herr f g h
      (fun i => (hgh.1 i).le.trans (by linarith)) (fun i => (hgh.2 i).le.trans (by linarith))
    rcases hlow with hbad | ⟨F, G, H, ht, hd⟩
    · exact False.elim (not_lt_of_ge hbad hpsmall)
    · exact ⟨F, G, H, ht, by linarith⟩
  · have hlow := low_two_boolean_alternative μ1 α ε τ t γ B m d hα hμ1 hmin1 hsum1 hsym1 hε hε1
      ht0 ht1 hγ hB hderiv hm hη herr g h f
      (fun i => (hhf.1 i).le.trans (by linarith)) (fun i => (hhf.2 i).le.trans (by linarith))
    rcases hlow with hbad | ⟨G, H, F, ht, hd⟩
    · rw [hp1] at hbad
      exact False.elim (not_lt_of_ge hbad hpsmall)
    · exact ⟨F, G, H, ht.rotate.rotate, by linarith⟩

private lemma geometric_truncation_choice (α γ : ℝ) (hα : 0 < α) (hγ : 0 < γ) (hγ1 : γ < 1)
    (hαγ : α * γ ≤ 1) :
    ∃ d : ℕ, (d : ℝ) ≤ Real.log (1 / γ) / (α * γ) + 1 ∧
      0 ≤ (1 - α * γ) ^ d ∧ (1 - α * γ) ^ d ≤ γ := by
  let d := Nat.ceil (Real.log (1 / γ) / (α * γ))
  have hlog : 0 < Real.log (1 / γ) := Real.log_pos ((one_lt_div hγ).mpr hγ1)
  have hden : 0 < α * γ := mul_pos hα hγ
  have hdlo : Real.log (1 / γ) / (α * γ) ≤ (d : ℝ) := Nat.le_ceil _
  have hdhi : (d : ℝ) < Real.log (1 / γ) / (α * γ) + 1 :=
    Nat.ceil_lt_add_one (div_nonneg hlog.le hden.le)
  refine ⟨d, hdhi.le, pow_nonneg (sub_nonneg.mpr hαγ) _, ?_⟩
  have he : 1 - α * γ ≤ Real.exp (-α * γ) := by
    have h := Real.add_one_le_exp (-α * γ)
    linarith
  have hp := pow_le_pow_left₀ (sub_nonneg.mpr hαγ) he d
  have hexp : Real.exp (-α * γ) ^ d = Real.exp (-(d : ℝ) * α * γ) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [hexp] at hp
  have hd : Real.log (1 / γ) ≤ (d : ℝ) * (α * γ) := (div_le_iff₀ hden).mp hdlo
  have hlog' : -Real.log (1 / γ) = Real.log γ := by rw [one_div, Real.log_inv, neg_neg]
  calc
    _ ≤ Real.exp (-(d : ℝ) * α * γ) := hp
    _ ≤ Real.exp (-Real.log (1 / γ)) := Real.exp_le_exp.mpr (by nlinarith)
    _ = γ := by rw [hlog', Real.exp_log hγ]

private lemma inverse_power_bounds (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (q : ℕ) :
    0 < ε ^ (q + 1) ∧ ε ^ (q + 1) ≤ 1 ∧ ε ^ (q + 1) ≤ ε ∧
      1 ≤ 1 / ε ^ (q + 1) ∧ 1 / ε ≤ 1 / ε ^ (q + 1) := by
  have hp : 0 < ε ^ (q + 1) := pow_pos hε _
  have hp1 : ε ^ (q + 1) ≤ 1 := pow_le_one₀ hε.le hε1
  have hpe : ε ^ (q + 1) ≤ ε := by
    simpa only [pow_one] using pow_le_pow_of_le_one hε.le hε1 (Nat.le_add_left 1 q)
  exact ⟨hp, hp1, hpe, (le_div_iff₀ hp).mpr (by simpa using hp1),
    one_div_le_one_div_of_le hp hpe⟩

private lemma log_reciprocal_power_bound (A ε γ : ℝ) (q : ℕ)
    (hA : 1 ≤ A) (hε : 0 < ε) (hε1 : ε ≤ 1) (hγ : γ = ε ^ q / A) :
    Real.log (1 / γ) ≤ (A + q) / ε := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hp : ε ^ q ≠ 0 := pow_ne_zero _ hε.ne'
  have hlogA : Real.log A ≤ A := (Real.log_le_sub_one_of_pos hA0).trans (by linarith)
  have hlogε : -Real.log ε ≤ 1 / ε := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hε)
    rw [one_div, Real.log_inv] at h
    rw [one_div]
    linarith
  have hAε : A ≤ A / ε := by
    rw [le_div_iff₀ hε]
    exact mul_le_of_le_one_right hA0.le hε1
  rw [hγ, one_div, Real.log_inv, Real.log_div hp hA0.ne', Real.log_pow]
  have hmul := mul_le_mul_of_nonneg_left hlogε (Nat.cast_nonneg q)
  have hmul' : (q : ℝ) * -Real.log ε ≤ (q : ℝ) / ε := by simpa [div_eq_mul_inv] using hmul
  calc
    -(↑q * Real.log ε - Real.log A) ≤ A / ε + (q : ℝ) / ε := by nlinarith only [hmul', hAε, hlogA]
    _ = _ := by ring

private lemma truncation_degree_power_bound (A α ε γ : ℝ) (q d : ℕ)
    (hA : 1 ≤ A) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hγ : γ = ε ^ q / A)
    (hd : (d : ℝ) ≤ Real.log (1 / γ) / (α * γ) + 1) :
    (d : ℝ) ≤ (A * (A + q) / α + 1) / ε ^ (q + 1) := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hlog := log_reciprocal_power_bound A ε γ q hA hε hε1 hγ
  have hh := div_le_div_of_nonneg_right hlog (mul_pos hα hγ0).le
  have he : ((A + q) / ε) / (α * γ) = (A * (A + q) / α) / ε ^ (q + 1) := by
    rw [hγ, pow_succ]
    field_simp
  rw [he] at hh
  have hone := (inverse_power_bounds ε hε hε1 q).2.2.2.1
  have hsum := add_le_add hh hone
  have he' : (A * (A + q) / α) / ε ^ (q + 1) + 1 / ε ^ (q + 1) =
      (A * (A + q) / α + 1) / ε ^ (q + 1) := by ring
  rw [he'] at hsum
  exact hd.trans hsum

private lemma influence_threshold_log_bound (A α ε γ τ B : ℝ) (q d : ℕ)
    (hA : 1 ≤ A) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B)
    (hγ : γ = ε ^ q / A)
    (hd : (d : ℝ) ≤ Real.log (1 / γ) / (α * γ) + 1)
    (hτ : τ = (γ ^ 3 / (100 * (B + 1) * (d + 1) * (3 : ℝ) ^ d)) ^ 2) :
    -Real.log (τ / 2) ≤
      (202 + 2 * (B + 1) + 8 * (A * (A + q) / α + 1) + 6 * (A + q)) / ε ^ (q + 1) := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hB1 : 0 < B + 1 := by linarith
  have hd1 : (0 : ℝ) < d + 1 := by positivity
  have hp3 : (0 : ℝ) < 3 ^ d := pow_pos (by norm_num) _
  have hden : 0 < 100 * (B + 1) * (d + 1) * (3 : ℝ) ^ d := by positivity
  have hfrac : 0 < γ ^ 3 / (100 * (B + 1) * (d + 1) * (3 : ℝ) ^ d) := by positivity
  have hlogγ := log_reciprocal_power_bound A ε γ q hA hε hε1 hγ
  rw [one_div, Real.log_inv] at hlogγ
  have hdeg := truncation_degree_power_bound A α ε γ q d hA hα hε hε1 hγ hd
  have hlog2 : Real.log 2 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog100 : Real.log 100 ≤ 100 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlogB : Real.log (B + 1) ≤ B + 1 := (Real.log_le_sub_one_of_pos hB1).trans (by linarith)
  have hlogd : Real.log ((d : ℝ) + 1) ≤ d := by
    simpa using Real.log_le_sub_one_of_pos hd1
  have hlog3 : Real.log 3 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have hlog3d := mul_le_mul_of_nonneg_left hlog3 (Nat.cast_nonneg d)
  have he : -Real.log (τ / 2) = Real.log 2 - 6 * Real.log γ + 2 * Real.log 100 +
      2 * Real.log (B + 1) + 2 * Real.log ((d : ℝ) + 1) + 2 * (d : ℝ) * Real.log 3 := by
    rw [hτ, Real.log_div (pow_ne_zero _ hfrac.ne') (by norm_num), Real.log_pow,
      Real.log_div (pow_ne_zero _ hγ0.ne') hden.ne', Real.log_pow,
      Real.log_mul (by positivity) hp3.ne', Real.log_mul (by positivity) hd1.ne',
      Real.log_mul (by norm_num) hB1.ne', Real.log_pow]
    ring
  rw [he]
  have hfirst : Real.log 2 - 6 * Real.log γ + 2 * Real.log 100 + 2 * Real.log (B + 1) +
      2 * Real.log ((d : ℝ) + 1) + 2 * (d : ℝ) * Real.log 3 ≤
      202 + 2 * (B + 1) + 8 * (d : ℝ) + 6 * ((A + q) / ε) := by linarith
  apply hfirst.trans
  have hpow := inverse_power_bounds ε hε hε1 q
  have hconst := mul_le_mul_of_nonneg_left hpow.2.2.2.1 (show 0 ≤ 202 + 2 * (B + 1) by linarith)
  have hgamma := mul_le_mul_of_nonneg_left hpow.2.2.2.2 (show 0 ≤ 6 * (A + q) by positivity)
  have hgamma' : 6 * ((A + q) / ε) ≤ 6 * (A + q) * (1 / ε ^ (q + 1)) := by
    convert hgamma using 1
    ring
  have hdeg8 := mul_le_mul_of_nonneg_left hdeg (show (0 : ℝ) ≤ 8 by norm_num)
  calc
    _ ≤ (202 + 2 * (B + 1)) * (1 / ε ^ (q + 1)) +
        8 * ((A * (A + q) / α + 1) / ε ^ (q + 1)) +
        (6 * (A + q)) * (1 / ε ^ (q + 1)) := by nlinarith only [hconst, hgamma', hdeg8]
    _ = _ := by ring

private lemma exp_lower_bound_of_neg_log (x C ε : ℝ) (p : ℕ)
    (hx : 0 < x) (_hε : 0 < ε) (h : -Real.log x ≤ C / ε ^ p) :
    Real.exp (-C / ε ^ p) ≤ x := by
  rw [← Real.exp_log hx]
  exact Real.exp_le_exp.mpr (by rw [neg_div]; linarith)

private lemma threshold_min_log_bound (A α ε γ τ B : ℝ) (q d N : ℕ)
    (hA : 1 ≤ A) (hα : 0 < α) (_hα1 : α ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1) (hB : 0 ≤ B)
    (hγ : γ = ε ^ q / A)
    (hd : (d : ℝ) ≤ Real.log (1 / γ) / (α * γ) + 1)
    (hτ : τ = (γ ^ 3 / (100 * (B + 1) * (d + 1) * (3 : ℝ) ^ d)) ^ 2) :
    Real.exp (-(2 / α + (N : ℝ) *
        (202 + 2 * (B + 1) + 8 * (A * (A + q) / α + 1) + 6 * (A + q)) + A + q) / ε ^ (q + 1)) ≤
      min (α ^ 2 * (τ / 2) ^ N) (α * γ) := by
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hτlog := influence_threshold_log_bound A α ε γ τ B q d hA hα hε hε1 hB hγ hd hτ
  have hγlog := log_reciprocal_power_bound A ε γ q hA hε hε1 hγ
  rw [one_div, Real.log_inv] at hγlog
  have hαlog : -Real.log α ≤ 1 / α := by
    have h := Real.log_le_sub_one_of_pos (one_div_pos.mpr hα)
    rw [one_div, Real.log_inv] at h
    rw [one_div]
    linarith
  have hαlog2 : -2 * Real.log α ≤ 2 / α := by
    have hh := mul_le_mul_of_nonneg_left hαlog (show (0 : ℝ) ≤ 2 by norm_num)
    convert hh using 1 <;> ring
  have hip := inverse_power_bounds ε hε hε1 q
  let D := 202 + 2 * (B + 1) + 8 * (A * (A + q) / α + 1) + 6 * (A + q)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hαscale := mul_le_mul_of_nonneg_left hip.2.2.2.1 (show 0 ≤ 2 / α by positivity)
  have hN := mul_le_mul_of_nonneg_left hτlog (Nat.cast_nonneg N)
  have hG := mul_le_mul_of_nonneg_left hip.2.2.2.2 (show 0 ≤ A + q by positivity)
  have hX : -Real.log (α ^ 2 * (τ / 2) ^ N) ≤
      (2 / α + (N : ℝ) * D + A + q) / ε ^ (q + 1) := by
    rw [Real.log_mul (pow_ne_zero _ hα.ne') (pow_ne_zero _ (div_pos hτ0 (by norm_num)).ne'),
      Real.log_pow, Real.log_pow]
    have hn : 0 ≤ (A + q) / ε ^ (q + 1) := by positivity
    have he : 2 / α * (1 / ε ^ (q + 1)) = (2 / α) / ε ^ (q + 1) := by ring
    rw [he] at hαscale
    have hN' : -(N : ℝ) * Real.log (τ / 2) ≤ ((N : ℝ) * D) / ε ^ (q + 1) := by
      dsimp [D]
      convert hN using 1 <;> ring
    have hadd := add_le_add hαscale hN'
    calc
      -(↑2 * Real.log α + ↑N * Real.log (τ / 2)) ≤ (2 / α) / ε ^ (q + 1) + ((N : ℝ) * D) / ε ^ (q + 1) := by
        nlinarith only [hαlog2, hαscale, hN']
      _ ≤ _ := by
        rw [show (2 / α + (N : ℝ) * D + A + q) / ε ^ (q + 1) =
          (2 / α) / ε ^ (q + 1) + ((N : ℝ) * D) / ε ^ (q + 1) + (A + q) / ε ^ (q + 1) by ring]
        exact le_add_of_nonneg_right hn
  have hY : -Real.log (α * γ) ≤
      (2 / α + (N : ℝ) * D + A + q) / ε ^ (q + 1) := by
    rw [Real.log_mul hα.ne' hγ0.ne']
    have hG' : (A + q) / ε ≤ (A + q) / ε ^ (q + 1) := by
      convert hG using 1 <;> ring
    have hnd : 0 ≤ ((N : ℝ) * D) / ε ^ (q + 1) := by positivity
    have h1 : 1 / α ≤ 2 / α := by apply div_le_div_of_nonneg_right (by norm_num) hα.le
    have hαscale' : 2 / α ≤ (2 / α) / ε ^ (q + 1) := by
      convert hαscale using 1 <;> ring
    calc
      -(Real.log α + Real.log γ) ≤ (2 / α) / ε ^ (q + 1) + (A + q) / ε ^ (q + 1) := by
        linarith
      _ ≤ _ := by
        rw [show (2 / α + (N : ℝ) * D + A + q) / ε ^ (q + 1) =
          (2 / α) / ε ^ (q + 1) + (A + q) / ε ^ (q + 1) + ((N : ℝ) * D) / ε ^ (q + 1) by ring]
        exact le_add_of_nonneg_right hnd
  exact le_min (exp_lower_bound_of_neg_log _ _ _ _ (by positivity) hε hX)
    (exp_lower_bound_of_neg_log _ _ _ _ (mul_pos hα hγ0) hε hY)

private lemma exponential_precision_transfer (C α ε p : ℝ) (q : ℕ)
    (hC : 0 ≤ C) (hα : 0 < α) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hq : (q : ℝ) ≤ p) :
    Real.exp (-(α * C) / (α * ε ^ p)) ≤ Real.exp (-C / ε ^ q) := by
  have hp : ε ^ p ≤ ε ^ q := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hε hε1 hq
  have hden : 0 < ε ^ p := Real.rpow_pos_of_pos hε _
  have hmono := div_le_div_of_nonneg_left hC hden hp
  have he : -(α * C) / (α * ε ^ p) = -C / ε ^ p := by field_simp
  rw [he]
  apply Real.exp_le_exp.mpr
  rw [neg_div, neg_div]
  linarith

private lemma three_boolean_stability_exp (α : ℝ) (hα : 0 < α) (hα1 : α ≤ 1 / 6) :
    ∃ C : ℝ, 0 < C ∧ ∀ (ε : ℝ), 0 < ε → ε < 1 / 2 →
      ∀ (μ : TripleVote → ℝ),
      (∀ v, 0 ≤ μ v) → (∀ v, legalTripleVote v → α ≤ μ v) →
      (∀ v, ¬ legalTripleVote v → μ v = 0) →
      (∑ v, μ v) = 1 → (∀ v, μ (reverseTripleVote v) = μ v) →
      ∀ n (f g h : BooleanCube n → Bool),
        booleanParadox μ f g h < Real.exp (-C / (α * ε ^ (3 + 1 / (2 * α ^ 2)))) →
        ∃ F G H : BooleanCube n → Bool, TripleRuleTransitive F G H ∧
          cubeDistance f F + cubeDistance g G + cubeDistance h H ≤ 3 * ε := by
  classical
  obtain ⟨B, hB, hderiv⟩ := smoothPenalty_derivative_bounded
  obtain ⟨m, hm, hm1, hm2⟩ := dyadic_parameter_exists α hα hα1
  let q := 3 * 2 ^ m
  let N := 2 * 2 ^ m
  let A : ℝ := 1000 * 2 ^ q
  let D : ℝ := 202 + 2 * (B + 1) + 8 * (A * (A + q) / α + 1) + 6 * (A + q)
  let C : ℝ := α * (2 / α + (N : ℝ) * D + A + q)
  have hA : 1 ≤ A := by
    have hp : (1 : ℝ) ≤ 2 ^ q := one_le_pow₀ (by norm_num)
    dsimp [A]
    nlinarith
  have hC : 0 < C := by dsimp [C, D, A]; positivity
  refine ⟨C, hC, ?_⟩
  intro ε hε hε1 μ hμ hmin hlegal hsum hsym n f g h hp
  let δ : ℝ := (ε / 2) ^ q
  let γ := δ / 1000
  let t := 1 - α * γ
  have hγeq : γ = ε ^ q / A := by dsimp [γ, δ, A]; rw [div_pow]; ring
  have hδ0 : 0 < δ := by dsimp [δ]; positivity
  have hδ1 : δ ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have hγ0 : 0 < γ := by dsimp [γ]; positivity
  have hγ1 : γ < 1 := by dsimp [γ]; linarith
  have hαγ : α * γ ≤ 1 := by nlinarith
  obtain ⟨d, hd, hdt0, hdt1⟩ := geometric_truncation_choice α γ hα hγ0 hγ1 hαγ
  let τ := (γ ^ 3 / (100 * (B + 1) * (d + 1) * (3 : ℝ) ^ d)) ^ 2
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτsqrt : Real.sqrt τ = γ ^ 3 / (100 * (B + 1) * (d + 1) * (3 : ℝ) ^ d) :=
    Real.sqrt_sq (by positivity)
  have herr := low_parameter_error α ε δ γ τ t B m d hα hα1 hε hε1 hm rfl rfl rfl
    ⟨hdt0, hdt1⟩ hB.le hτsqrt.le
  have hb := threshold_min_log_bound A α ε γ τ B q d N hA hα (by linarith) hε (by linarith)
    hB.le hγeq hd rfl
  have hq : ((q + 1 : ℕ) : ℝ) ≤ 3 + 1 / (2 * α ^ 2) := by
    dsimp [q]
    norm_cast at hm2 ⊢
    norm_num only [Nat.cast_add, Nat.cast_one]
    linarith
  have htfer := exponential_precision_transfer (2 / α + (N : ℝ) * D + A + q)
    α ε (3 + 1 / (2 * α ^ 2)) (q + 1) (by dsimp [D]; positivity) hα hε (by linarith) hq
  change Real.exp (-C / (α * ε ^ (3 + 1 / (2 * α ^ 2)))) ≤ _ at htfer
  have hsmall := hp.trans_le (htfer.trans hb)
  apply three_boolean_stability_parameters μ α ε τ t γ B m d hα hμ hmin hlegal hsum hsym
    hε hε1 hτ herr.2.1 herr.2.2.1 herr.1 hB.le hderiv (by linarith) herr.2.2.2.1 herr.2.2.2.2 f g h
  have hγδ : γ ≤ δ / 2 := by dsimp [γ]; linarith
  have hminle : min (α ^ 2 * (τ / 2) ^ N) (α * γ) ≤
      min (α ^ 2 * (τ / 2) ^ N) (α * (δ / 2)) :=
    min_le_min le_rfl (mul_le_mul_of_nonneg_left hγδ hα.le)
  exact hsmall.trans_le hminle

private def orderedComparison {k n : ℕ} (F : Constitution k n) (a b : Fin k) (x : Profile k n) : Bool :=
  if h : a < b then F x ⟨(a, b), h⟩
  else if h : b < a then !(F x ⟨(b, a), h⟩) else false

private lemma orderedComparison_swap {k n : ℕ} (F : Constitution k n) (a b : Fin k) (hab : a ≠ b)
    (x : Profile k n) : orderedComparison F a b x = !(orderedComparison F b a x) := by
  rcases lt_trichotomy a b with h | h | h
  · simp [orderedComparison, h, not_lt_of_ge h.le]
  · exact False.elim (hab h)
  · simp [orderedComparison, h, not_lt_of_ge h.le]

private lemma orderedComparison_true {k n : ℕ} (F : Constitution k n) (a b : Fin k) (x : Profile k n) :
    orderedComparison F a b x = true ↔ socialPreference (F x) a b := by
  unfold orderedComparison socialPreference
  split_ifs <;> simp

private lemma orderedComparison_independent {k n : ℕ} (F : Constitution k n)
    (hIIA : IndependentOfIrrelevantAlternatives F) (a b : Fin k) (x y : Profile k n)
    (hxy : ∀ i, decide ((x i) a < (x i) b) = decide ((y i) a < (y i) b)) :
    orderedComparison F a b x = orderedComparison F a b y := by
  rcases lt_trichotomy a b with hab | hab | hab
  · simp only [orderedComparison, hab, dite_true]
    apply hIIA
    exact hxy
  · subst b
    simp [orderedComparison]
  · simp only [orderedComparison, hab, not_lt_of_ge hab.le, dite_false, dite_true]
    congr 1
    apply hIIA
    intro i
    have heX : decide ((x i) b < (x i) a) = !(decide ((x i) a < (x i) b)) := by
      have hn : (x i) a ≠ (x i) b := fun he => (ne_of_gt hab) ((x i).injective he)
      by_cases h : (x i) a < (x i) b
      · simp [h, not_lt_of_ge h.le]
      · have h' := lt_of_le_of_ne (le_of_not_gt h) hn.symm
        simp [h, h']
    have heY : decide ((y i) b < (y i) a) = !(decide ((y i) a < (y i) b)) := by
      have hn : (y i) a ≠ (y i) b := fun he => (ne_of_gt hab) ((y i).injective he)
      by_cases h : (y i) a < (y i) b
      · simp [h, not_lt_of_ge h.le]
      · have h' := lt_of_le_of_ne (le_of_not_gt h) hn.symm
        simp [h, h']
    change decide ((x i) b < (x i) a) = decide ((y i) b < (y i) a)
    rw [heX, heY, hxy i]

private lemma comparison_vectors_surjective {k n : ℕ} (a b : Fin k) (hab : a ≠ b) (x : BooleanCube n) :
    ∃ σ : Profile k n, ∀ i, decide ((σ i) a < (σ i) b) = x i := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact ranking_comparison_surjective ⟨(a, b), h⟩ x
  · obtain ⟨σ, hσ⟩ := ranking_comparison_surjective (n := n) ⟨(b, a), h⟩ (fun i => !(x i))
    refine ⟨σ, ?_⟩
    intro i
    have hn : (σ i) a ≠ (σ i) b := fun he => hab ((σ i).injective he)
    have hh : decide ((σ i) b < (σ i) a) = !(x i) := hσ i
    by_cases ha : (σ i) a < (σ i) b
    · have hb : ¬ (σ i) b < (σ i) a := not_lt_of_ge ha.le
      cases hx : x i <;> simp [ha, hb, hx] at hh ⊢
    · have hb : (σ i) b < (σ i) a := lt_of_le_of_ne (le_of_not_gt ha) hn.symm
      cases hx : x i <;> simp [ha, hb, hx] at hh ⊢

private noncomputable def comparisonRule {k n : ℕ} (F : Constitution k n) (a b : Fin k) : BooleanCube n → Bool :=
  if hab : a ≠ b then
    fun x => orderedComparison F a b (Classical.choose (comparison_vectors_surjective a b hab x))
  else fun _ => false

private lemma comparisonRule_evaluate {k n : ℕ} (F : Constitution k n) (hIIA : IndependentOfIrrelevantAlternatives F)
    (a b : Fin k) (σ : Profile k n) :
    comparisonRule F a b (fun i => decide ((σ i) a < (σ i) b)) = orderedComparison F a b σ := by
  classical
  by_cases hab : a ≠ b
  · unfold comparisonRule
    rw [dite_eq_left hab]
    apply orderedComparison_independent F hIIA
    exact Classical.choose_spec (comparison_vectors_surjective a b hab _)
  · have he : a = b := not_not.mp hab
    subst b
    simp [comparisonRule, orderedComparison]

private lemma comparisonRule_swap {k n : ℕ} (F : Constitution k n) (hIIA : IndependentOfIrrelevantAlternatives F)
    (a b : Fin k) (hab : a ≠ b) (x : BooleanCube n) :
    comparisonRule F b a (fun i => !x i) = !(comparisonRule F a b x) := by
  obtain ⟨σ, hσ⟩ := comparison_vectors_surjective a b hab x
  have hσ' : (fun i => decide ((σ i) a < (σ i) b)) = x := funext hσ
  have hσrev : (fun i => decide ((σ i) b < (σ i) a)) = fun i => !x i := by
    funext i
    have hn : (σ i) a ≠ (σ i) b := fun he => hab ((σ i).injective he)
    have hi := hσ i
    by_cases h : (σ i) a < (σ i) b
    · have hr : ¬ (σ i) b < (σ i) a := not_lt_of_ge h.le
      simp [h] at hi
      simp [hr, ← hi]
    · have hr : (σ i) b < (σ i) a := lt_of_le_of_ne (le_of_not_gt h) hn.symm
      simp [h] at hi
      simp [hr, ← hi]
  rw [← hσrev, ← hσ', comparisonRule_evaluate F hIIA, comparisonRule_evaluate F hIIA]
  exact orderedComparison_swap F b a hab.symm σ

private def rankingTriple {k : ℕ} (a b c : Fin k) (r : Ranking k) : TripleVote :=
  (decide (r a < r b), decide (r b < r c), decide (r c < r a))

private lemma rankingTriple_legal {k : ℕ} (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (r : Ranking k) : legalTripleVote (rankingTriple a b c r) := by
  have hab' : r a ≠ r b := fun h => hab (r.injective h)
  have hbc' : r b ≠ r c := fun h => hbc (r.injective h)
  have hca' : r c ≠ r a := fun h => hca (r.injective h)
  intro he
  change decide (r a < r b) = decide (r b < r c) ∧ decide (r b < r c) = decide (r c < r a) at he
  by_cases h : r a < r b
  · have h' : r b < r c := of_decide_eq_true (he.1.symm.trans (decide_eq_true h))
    have h'' : r c < r a := of_decide_eq_true (he.2.symm.trans (decide_eq_true h'))
    exact lt_asymm (lt_trans h h') h''
  · have hba : r b < r a := lt_of_le_of_ne (le_of_not_gt h) hab'.symm
    have h' : ¬ r b < r c := of_decide_eq_false (he.1.symm.trans (decide_eq_false h))
    have h'' : ¬ r c < r a := of_decide_eq_false (he.2.symm.trans (decide_eq_false h'))
    have hcb : r c < r b := lt_of_le_of_ne (le_of_not_gt h') hbc'.symm
    have hac : r a < r c := lt_of_le_of_ne (le_of_not_gt h'') hca'.symm
    exact lt_asymm (lt_trans hcb hba) hac

private lemma decide_reverse_lt {k : ℕ} (a b : Fin k) (hab : a ≠ b) :
    decide (a.rev < b.rev) = !(decide (a < b)) := by
  simp only [Fin.rev_lt_rev]
  by_cases h : a < b
  · simp [h, not_lt_of_ge h.le]
  · have h' : b < a := lt_of_le_of_ne (le_of_not_gt h) hab.symm
    simp [h, h']

private lemma rankingTriple_reverse {k : ℕ} (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (r : Ranking k) : rankingTriple a b c (reverseRanking r) = reverseTripleVote (rankingTriple a b c r) := by
  unfold rankingTriple reverseRanking reverseTripleVote
  simp only [Equiv.trans_apply, Fin.revPerm_apply]
  rw [decide_reverse_lt _ _ (fun h => hab (r.injective h)),
    decide_reverse_lt _ _ (fun h => hbc (r.injective h)),
    decide_reverse_lt _ _ (fun h => hca (r.injective h))]

private def labelCycle {k : ℕ} (a b c : Fin k) : Ranking k := (Equiv.swap a c).trans (Equiv.swap a b)

private lemma labelCycle_a {k : ℕ} (a b c : Fin k) (hbc : b ≠ c) (hca : c ≠ a) : labelCycle a b c a = c := by
  simp [labelCycle, Equiv.swap_apply_def, hca, Ne.symm hbc]

private lemma labelCycle_b {k : ℕ} (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) : labelCycle a b c b = a := by
  simp [labelCycle, Equiv.swap_apply_def, hbc, Ne.symm hab]

private lemma labelCycle_c {k : ℕ} (a b c : Fin k) (_hab : a ≠ b) (_hca : c ≠ a) : labelCycle a b c c = b := by
  simp [labelCycle]

private def rankingLeftEquiv {k : ℕ} (p : Ranking k) : Ranking k ≃ Ranking k where
  toFun := fun r => p.trans r
  invFun := fun r => p.symm.trans r
  left_inv r := by ext a; simp
  right_inv r := by ext a; simp

private lemma rankingTriple_rotate {k : ℕ} (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (r : Ranking k) : rankingTriple a b c ((labelCycle a b c).trans r) =
      rotateTripleVote (rankingTriple a b c r) := by
  simp [rankingTriple, rotateTripleVote, labelCycle_a a b c hbc hca, labelCycle_b a b c hab hbc,
    labelCycle_c a b c hab hca]

private noncomputable def tripleFiberCount {k : ℕ} (a b c : Fin k) (v : TripleVote) : ℝ :=
  ∑ r : Ranking k, if rankingTriple a b c r = v then 1 else 0

private lemma tripleFiberCount_rotate {k : ℕ} (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (v : TripleVote) : tripleFiberCount a b c (rotateTripleVote v) = tripleFiberCount a b c v := by
  classical
  unfold tripleFiberCount
  rw [← Equiv.sum_comp (rankingLeftEquiv (labelCycle a b c))]
  apply Finset.sum_congr rfl
  intro r _
  change (if rankingTriple a b c ((labelCycle a b c).trans r) = rotateTripleVote v then (1 : ℝ) else 0) = _
  rw [rankingTriple_rotate a b c hab hbc hca]
  have hi : Function.Injective rotateTripleVote := tripleRotationEquiv.injective
  simp only [hi.eq_iff]

private lemma reverseTripleVote_involutive : Function.Involutive reverseTripleVote := by
  rintro ⟨a, b, c⟩
  simp [reverseTripleVote]

private lemma tripleFiberCount_reverse {k : ℕ} (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (v : TripleVote) : tripleFiberCount a b c (reverseTripleVote v) = tripleFiberCount a b c v := by
  classical
  unfold tripleFiberCount
  rw [← Equiv.sum_comp (reverseRanking_involutive.toPerm reverseRanking)]
  apply Finset.sum_congr rfl
  intro r _
  change (if rankingTriple a b c (reverseRanking r) = reverseTripleVote v then (1 : ℝ) else 0) = _
  rw [rankingTriple_reverse a b c hab hbc hca]
  simp only [reverseTripleVote_involutive.injective.eq_iff]

private lemma tripleFiberCount_illegal {k : ℕ} (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (v : TripleVote) (hv : ¬ legalTripleVote v) : tripleFiberCount a b c v = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro r _
  have hn : rankingTriple a b c r ≠ v := fun h => hv (h ▸ rankingTriple_legal a b c hab hbc hca r)
  exact ite_eq_right hn

private lemma tripleFiberCount_total {k : ℕ} (a b c : Fin k) :
    (∑ v : TripleVote, tripleFiberCount a b c v) = (k.factorial : ℝ) := by
  unfold tripleFiberCount
  rw [Finset.sum_comm]
  simp [Ranking, Fintype.card_perm]

private lemma tripleFiberCount_exact {k : ℕ} (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a)
    (v : TripleVote) (hv : legalTripleVote v) : tripleFiberCount a b c v = (k.factorial : ℝ) / 6 := by
  have hrot1 := tripleFiberCount_rotate a b c hab hbc hca (true, true, false)
  have hrot2 := tripleFiberCount_rotate a b c hab hbc hca (false, true, true)
  have hrev1 := tripleFiberCount_reverse a b c hab hbc hca (true, true, false)
  have hrev2 := tripleFiberCount_reverse a b c hab hbc hca (false, true, true)
  have hrev3 := tripleFiberCount_reverse a b c hab hbc hca (true, false, true)
  simp only [rotateTripleVote, reverseTripleVote, Bool.not_true, Bool.not_false] at hrot1 hrot2 hrev1 hrev2 hrev3
  have hbad1 := tripleFiberCount_illegal a b c hab hbc hca (true, true, true) (by simp [legalTripleVote])
  have hbad2 := tripleFiberCount_illegal a b c hab hbc hca (false, false, false) (by simp [legalTripleVote])
  have hsum := tripleFiberCount_total a b c
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, hbad1, hbad2] at hsum
  rcases v with ⟨x, y, z⟩
  cases x <;> cases y <;> cases z <;> simp only [legalTripleVote, and_self, not_true_eq_false] at hv
  all_goals linarith

private noncomputable def tripleMarginal {k : ℕ} (μ : Ranking k → ℝ) (a b c : Fin k) (v : TripleVote) : ℝ :=
  ∑ r : Ranking k, if rankingTriple a b c r = v then μ r else 0

private lemma tripleMarginal_nonneg {k : ℕ} (μ : Ranking k → ℝ) (hμ : ∀ r, 0 ≤ μ r)
    (a b c : Fin k) (v : TripleVote) : 0 ≤ tripleMarginal μ a b c v := by
  classical
  apply Finset.sum_nonneg
  intro r _
  split_ifs
  · exact hμ r
  · exact le_rfl

private lemma tripleMarginal_sum {k : ℕ} (μ : Ranking k → ℝ) (hsum : (∑ r, μ r) = 1) (a b c : Fin k) :
    (∑ v, tripleMarginal μ a b c v) = 1 := by
  unfold tripleMarginal
  rw [Finset.sum_comm]
  simpa using hsum

private lemma tripleMarginal_symmetric {k : ℕ} (μ : Ranking k → ℝ)
    (hsym : ∀ r, μ (reverseRanking r) = μ r)
    (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (v : TripleVote) :
    tripleMarginal μ a b c (reverseTripleVote v) = tripleMarginal μ a b c v := by
  classical
  unfold tripleMarginal
  rw [← Equiv.sum_comp (reverseRanking_involutive.toPerm reverseRanking)]
  apply Finset.sum_congr rfl
  intro r _
  change (if rankingTriple a b c (reverseRanking r) = reverseTripleVote v then μ (reverseRanking r) else 0) = _
  rw [rankingTriple_reverse a b c hab hbc hca, hsym]
  simp only [reverseTripleVote_involutive.injective.eq_iff]

private lemma tripleMarginal_illegal {k : ℕ} (μ : Ranking k → ℝ)
    (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (v : TripleVote)
    (hv : ¬ legalTripleVote v) : tripleMarginal μ a b c v = 0 := by
  classical
  apply Finset.sum_eq_zero
  intro r _
  have hn : rankingTriple a b c r ≠ v := fun h => hv (h ▸ rankingTriple_legal a b c hab hbc hca r)
  exact ite_eq_right hn

private lemma tripleMarginal_minimum {k : ℕ} (μ : Ranking k → ℝ) (β : ℝ) (hmin : ∀ r, β ≤ μ r)
    (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (v : TripleVote)
    (hv : legalTripleVote v) : (k.factorial : ℝ) * β / 6 ≤ tripleMarginal μ a b c v := by
  classical
  have h : tripleFiberCount a b c v * β ≤ tripleMarginal μ a b c v := by
    unfold tripleFiberCount tripleMarginal
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : rankingTriple a b c r = v
    · simp only [hr, ite_true, one_mul]
      exact hmin r
    · simp [hr]
  rw [tripleFiberCount_exact a b c hab hbc hca v hv] at h
  convert h using 1
  ring

private lemma profileProbability_tensor {k n : ℕ} (μ : Ranking k → ℝ) (E : Profile k n → Prop) [DecidablePred E] :
    profileProbability μ E = tensorAverage (fun _ : Fin n => μ) (fun x => if E x then 1 else 0) := by
  classical
  unfold profileProbability tensorAverage
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : E x <;> simp [hx]

private lemma orderedComparison_cycle_nontransitive {k n : ℕ} (F : Constitution k n)
    (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) (σ : Profile k n)
    (hcycle : orderedComparison F a b σ = orderedComparison F b c σ ∧
      orderedComparison F b c σ = orderedComparison F c a σ) :
    ¬ TransitiveOutcome (F σ) := by
  intro ht
  have htrans := (transitiveOutcome_iff_socialPreference (F σ)).mp ht
  cases he : orderedComparison F a b σ
  · have he1 : orderedComparison F b c σ = false := hcycle.1.symm.trans he
    have he2 : orderedComparison F c a σ = false := hcycle.2.symm.trans he1
    have hba : orderedComparison F b a σ = true := by rw [orderedComparison_swap F b a hab.symm, he]; rfl
    have hcb : orderedComparison F c b σ = true := by rw [orderedComparison_swap F c b hbc.symm, he1]; rfl
    have hac : orderedComparison F a c σ = true := by rw [orderedComparison_swap F a c hca.symm, he2]; rfl
    have hbad := htrans b a c ((orderedComparison_true F b a σ).mp hba) ((orderedComparison_true F a c σ).mp hac)
    exact socialPreference_asymm (F σ) b c hbad ((orderedComparison_true F c b σ).mp hcb)
  · have he1 : orderedComparison F b c σ = true := hcycle.1.symm.trans he
    have he2 : orderedComparison F c a σ = true := hcycle.2.symm.trans he1
    have hbad := htrans a b c ((orderedComparison_true F a b σ).mp he) ((orderedComparison_true F b c σ).mp he1)
    exact socialPreference_asymm (F σ) a c hbad ((orderedComparison_true F c a σ).mp he2)

private lemma restricted_paradox_le {k n : ℕ} (μ : Ranking k → ℝ) (hμ : ∀ r, 0 ≤ μ r)
    (F : Constitution k n) (hIIA : IndependentOfIrrelevantAlternatives F)
    (a b c : Fin k) (hab : a ≠ b) (hbc : b ≠ c) (hca : c ≠ a) :
    booleanParadox (tripleMarginal μ a b c) (comparisonRule F a b) (comparisonRule F b c) (comparisonRule F c a) ≤
      paradoxProbability μ F := by
  classical
  rw [booleanParadox_indicator]
  rw [← tensorAverage_pushforward (fun _ : Fin n => μ) (fun _ => tripleMarginal μ a b c)
    (fun _ => rankingTriple a b c) (fun _ _ => rfl)]
  have he (σ : Profile k n) :
      comparisonRule F a b (fun i => (rankingTriple a b c (σ i)).1) = orderedComparison F a b σ ∧
      comparisonRule F b c (fun i => (rankingTriple a b c (σ i)).2.1) = orderedComparison F b c σ ∧
      comparisonRule F c a (fun i => (rankingTriple a b c (σ i)).2.2) = orderedComparison F c a σ :=
    ⟨comparisonRule_evaluate F hIIA a b σ, comparisonRule_evaluate F hIIA b c σ,
      comparisonRule_evaluate F hIIA c a σ⟩
  unfold paradoxProbability
  rw [profileProbability_tensor]
  apply tensorAverage_mono _ (fun _ => hμ)
  intro σ
  simp only [(he σ).1, (he σ).2.1, (he σ).2.2]
  by_cases h : orderedComparison F a b σ = orderedComparison F b c σ ∧
    orderedComparison F b c σ = orderedComparison F c a σ
  · simp [h, orderedComparison_cycle_nontransitive F a b c hab hbc hca σ h]
  · split_ifs <;> norm_num

private def simpleRule {n : ℕ} (f : BooleanCube n → Bool) : Prop :=
  (∃ b, f = fun _ => b) ∨ (∃ i : Fin n, (f = fun x => x i) ∨ (f = fun x => !x i))

private lemma simpleRule_neg_input {n : ℕ} (f : BooleanCube n → Bool) (hf : simpleRule f) :
    simpleRule (fun x => !(f (fun i => !x i))) := by
  rcases hf with ⟨b, rfl⟩ | ⟨i, rfl | rfl⟩
  · exact Or.inl ⟨!b, rfl⟩
  · exact Or.inr ⟨i, Or.inl (by funext x; simp)⟩
  · exact Or.inr ⟨i, Or.inr (by funext x; simp)⟩

private lemma coordinate_character {n : ℕ} (i : Fin n) (x : BooleanCube n) :
    boolSign (x i) = walshCharacter {i} x := by simp [walshCharacter, _root_.BooleanCube.cubeChi]

private lemma coordinate_balanced {n : ℕ} (i : Fin n) (b : Bool) : cubeProbability (fun x => x i = b) = 1 / 2 := by
  classical
  have hz := walshCharacter_average ({i} : Finset (Fin n))
  simp only [Finset.singleton_ne_empty, ite_false] at hz
  have he : cubeAverage (fun x : BooleanCube n => boolSign (x i)) = 0 := by
    simp only [coordinate_character i]
    exact hz
  have hid (x : BooleanCube n) : (if x i = b then (1 : ℝ) else 0) =
      (1 + boolSign b * boolSign (x i)) / 2 := by cases b <;> cases x i <;> norm_num [boolSign]
  rw [cubeProbability_eq_average]
  simp only [hid, cubeAverage_div_const, cubeAverage_add, cubeAverage_const_mul, cubeAverage_const, he,
    mul_zero, add_zero]

private lemma coordinates_independent {n : ℕ} (i j : Fin n) (hij : i ≠ j) (b c : Bool) :
    cubeProbability (fun x => x i = b ∧ x j = c) = 1 / 4 := by
  classical
  have hi := walshCharacter_average ({i} : Finset (Fin n))
  have hj := walshCharacter_average ({j} : Finset (Fin n))
  have hij' : ({i} : Finset (Fin n)) ≠ {j} := by simpa using hij
  have hprod := walshCharacter_mul_average ({i} : Finset (Fin n)) {j}
  simp only [Finset.singleton_ne_empty, ite_false] at hi hj
  rw [ite_eq_right hij'] at hprod
  have he (x : BooleanCube n) : (if x i = b ∧ x j = c then (1 : ℝ) else 0) =
      (1 + boolSign b * boolSign (x i) + boolSign c * boolSign (x j) +
        (boolSign b * boolSign c) * (boolSign (x i) * boolSign (x j))) / 4 := by
    cases b <;> cases c <;> cases x i <;> cases x j <;> norm_num [boolSign]
  rw [cubeProbability_eq_average]
  simp only [he, cubeAverage_div_const, cubeAverage_add, cubeAverage_const_mul, coordinate_character i,
    coordinate_character j, cubeAverage_const, hi, hj, hprod, mul_zero, add_zero]

private lemma cubeProbability_congr {n : ℕ} {E H : BooleanCube n → Prop} (h : ∀ x, E x ↔ H x) :
    cubeProbability E = cubeProbability H := by
  classical
  apply le_antisymm
  · exact cubeProbability_mono (fun x hx => (h x).mp hx)
  · exact cubeProbability_mono (fun x hx => (h x).mpr hx)

private lemma simpleRule_separation {n : ℕ} (f g : BooleanCube n → Bool) (hf : simpleRule f) (hg : simpleRule g)
    (hne : f ≠ g) : (1 / 2 : ℝ) ≤ cubeDistance f g := by
  classical
  have hconst (b c : Bool) (hbc : b ≠ c) : cubeDistance (fun _ : BooleanCube n => b) (fun _ => c) = 1 := by
    unfold cubeDistance cubeProbability
    simp [hbc, cubeAverage_const]
  have hcoord (i : Fin n) (b : Bool) : cubeDistance (fun _ : BooleanCube n => b) (fun x => x i) = 1 / 2 := by
    unfold cubeDistance
    have he : cubeProbability (fun x : BooleanCube n => b ≠ x i) = cubeProbability (fun x => x i = !b) :=
      cubeProbability_congr (fun x => by cases b <;> cases x i <;> simp)
    rw [he, coordinate_balanced]
  have hcoordnot (i : Fin n) (b : Bool) : cubeDistance (fun _ : BooleanCube n => b) (fun x => !x i) = 1 / 2 := by
    unfold cubeDistance
    have he : cubeProbability (fun x : BooleanCube n => b ≠ !x i) = cubeProbability (fun x => x i = b) :=
      cubeProbability_congr (fun x => by cases b <;> cases x i <;> simp)
    rw [he, coordinate_balanced]
  have hcoords (i j : Fin n) (hij : i ≠ j) (f g : Bool → Bool)
      (hf : Function.Bijective f) (hg : Function.Bijective g) :
      (1 / 2 : ℝ) ≤ cubeDistance (fun x => f (x i)) (fun x => g (x j)) := by
    obtain ⟨b, hb⟩ := hg.2 (!(f false))
    obtain ⟨c, hc⟩ := hg.2 (!(f true))
    have he (x : BooleanCube n) :
        (if f (x i) ≠ g (x j) then (1 : ℝ) else 0) =
          (if x i = false ∧ x j = b then 1 else 0) +
          (if x i = true ∧ x j = c then 1 else 0) := by
      have h0 : f false ≠ g (x j) ↔ x j = b := by
        rw [ne_comm, ← bool_eq_not_iff, ← hb]
        exact hg.1.eq_iff
      have h1 : f true ≠ g (x j) ↔ x j = c := by
        rw [ne_comm, ← bool_eq_not_iff, ← hc]
        exact hg.1.eq_iff
      cases x i <;> simp [h0, h1]
    unfold cubeDistance
    rw [cubeProbability_eq_average]
    simp only [he, cubeAverage_add]
    rw [← cubeProbability_eq_average, ← cubeProbability_eq_average,
      coordinates_independent i j hij false b, coordinates_independent i j hij true c]
    norm_num
  rcases hf with ⟨b, rfl⟩ | ⟨i, rfl | rfl⟩
  · rcases hg with ⟨c, rfl⟩ | ⟨i, rfl | rfl⟩
    · have hbc : b ≠ c := fun h => hne (by rw [h])
      rw [hconst b c hbc]
      norm_num
    · rw [hcoord]
    · rw [hcoordnot]
  · rcases hg with ⟨b, rfl⟩ | ⟨j, rfl | rfl⟩
    · rw [cubeDistance_symm, hcoord]
    · by_cases hij : i = j
      · subst j
        exact False.elim (hne rfl)
      · exact hcoords i j hij id id Function.bijective_id Function.bijective_id
    · by_cases hij : i = j
      · subst j
        have he : cubeDistance (fun x : BooleanCube n => x i) (fun x => !x i) = 1 := by
          unfold cubeDistance
          rw [cubeProbability_congr (H := fun _ => True) (fun x => by cases x i <;> simp), cubeProbability_true]
        rw [he]
        norm_num
      · exact hcoords i j hij id Bool.not Function.bijective_id Bool.involutive_not.bijective
  · rcases hg with ⟨b, rfl⟩ | ⟨j, rfl | rfl⟩
    · rw [cubeDistance_symm, hcoordnot]
    · by_cases hij : i = j
      · subst j
        have he : cubeDistance (fun x : BooleanCube n => !x i) (fun x => x i) = 1 := by
          unfold cubeDistance
          rw [cubeProbability_congr (H := fun _ => True) (fun x => by cases x i <;> simp), cubeProbability_true]
        rw [he]
        norm_num
      · exact hcoords i j hij Bool.not id Bool.involutive_not.bijective Function.bijective_id
    · by_cases hij : i = j
      · subst j
        exact False.elim (hne rfl)
      · exact hcoords i j hij Bool.not Bool.not Bool.involutive_not.bijective Bool.involutive_not.bijective

private lemma unique_near_simpleRule {n : ℕ} (f g h : BooleanCube n → Bool) (ε : ℝ)
    (hε : ε < 1 / 4) (hg : simpleRule g) (hh : simpleRule h)
    (hfg : cubeDistance f g ≤ ε) (hfh : cubeDistance f h ≤ ε) : g = h := by
  by_contra hne
  have hsep := simpleRule_separation g h hg hh hne
  have htri := cubeDistance_triangle g f h
  rw [cubeDistance_symm g f] at htri
  linarith

private noncomputable def roundRule {n : ℕ} (f : BooleanCube n → Bool) (ε : ℝ) : BooleanCube n → Bool := by
  classical
  exact if h : ∃ g, simpleRule g ∧ cubeDistance f g ≤ ε then Classical.choose h else f

private lemma roundRule_near_simple {n : ℕ} (f g : BooleanCube n → Bool) (ε : ℝ) (hε : ε < 1 / 4)
    (hg : simpleRule g) (hfg : cubeDistance f g ≤ ε) : roundRule f ε = g := by
  classical
  have h : ∃ g, simpleRule g ∧ cubeDistance f g ≤ ε := ⟨g, hg, hfg⟩
  unfold roundRule
  rw [dite_eq_left h]
  exact unique_near_simpleRule f _ g ε hε (Classical.choose_spec h).1 hg (Classical.choose_spec h).2 hfg

private lemma roundRule_close {n : ℕ} (f : BooleanCube n → Bool) (ε : ℝ) (hε : 0 ≤ ε) :
    cubeDistance f (roundRule f ε) ≤ ε := by
  classical
  unfold roundRule
  split_ifs with h
  · exact (Classical.choose_spec h).2
  · rw [cubeDistance_self]
    exact hε

private lemma cubeDistance_neg_input {n : ℕ} (f g : BooleanCube n → Bool) :
    cubeDistance (fun x => !(f (fun i => !x i))) (fun x => !(g (fun i => !x i))) = cubeDistance f g := by
  classical
  let e : BooleanCube n ≃ BooleanCube n :=
    { toFun := fun x i => !x i
      invFun := fun x i => !x i
      left_inv := by intro x; funext i; simp
      right_inv := by intro x; funext i; simp }
  unfold cubeDistance
  rw [cubeProbability_eq_average, cubeProbability_eq_average]
  have he (x : BooleanCube n) : ((!(f (fun i => !x i))) ≠ (!(g (fun i => !x i)))) ↔ f (e x) ≠ g (e x) := by simp [e]
  calc
    _ = cubeAverage (fun x => if f (e x) ≠ g (e x) then (1 : ℝ) else 0) := by
      congr 1
      funext x
      simp only [he]
    _ = _ := cubeAverage_equiv e (fun x => if f x ≠ g x then (1 : ℝ) else 0)

private lemma roundRule_neg_input {n : ℕ} (f : BooleanCube n → Bool) (ε : ℝ) (hε : ε < 1 / 4) :
    roundRule (fun x => !(f (fun i => !x i))) ε = fun x => !(roundRule f ε (fun i => !x i)) := by
  classical
  by_cases h : ∃ g, simpleRule g ∧ cubeDistance f g ≤ ε
  · obtain ⟨g, hg, hd⟩ := h
    rw [roundRule_near_simple f g ε hε hg hd]
    exact roundRule_near_simple _ _ ε hε (simpleRule_neg_input g hg) (by rwa [cubeDistance_neg_input])
  · have h' : ¬ ∃ g, simpleRule g ∧ cubeDistance (fun x => !(f (fun i => !x i))) g ≤ ε := by
      rintro ⟨g, hg, hd⟩
      apply h
      refine ⟨fun x => !(g (fun i => !x i)), simpleRule_neg_input g hg, ?_⟩
      have he := cubeDistance_neg_input (fun x => !(f (fun i => !x i))) g
      have hf : (fun x => !(!(f (fun j => !(!x j))))) = f := by funext x; simp
      rw [hf] at he
      rwa [he]
    simp [roundRule, h, h']

private lemma round_triple_transitive {n : ℕ} (f g h F G H : BooleanCube n → Bool) (ε : ℝ)
    (hε : ε < 1 / 4) (ht : TripleRuleTransitive F G H)
    (hf : cubeDistance f F ≤ ε) (hg : cubeDistance g G ≤ ε) (hh : cubeDistance h H ≤ ε) :
    TripleRuleTransitive (roundRule f ε) (roundRule g ε) (roundRule h ε) := by
  rcases exact_three_rule_classification F G H ht with hdeg | ⟨i, hid | hnot⟩
  · rcases hdeg with ⟨b, hF, hG⟩ | ⟨b, hG, hH⟩ | ⟨b, hH, hF⟩
    · have heF : F = fun _ => b := funext hF
      have heG : G = fun _ => !b := funext hG
      rw [roundRule_near_simple f F ε hε (Or.inl ⟨b, heF⟩) hf,
        roundRule_near_simple g G ε hε (Or.inl ⟨!b, heG⟩) hg]
      intro x y z hv hc
      have hn : b ≠ !b := by cases b <;> simp
      exact hn ((hF x).symm.trans (hc.1.trans (hG y)))
    · have heG : G = fun _ => b := funext hG
      have heH : H = fun _ => !b := funext hH
      rw [roundRule_near_simple g G ε hε (Or.inl ⟨b, heG⟩) hg,
        roundRule_near_simple h H ε hε (Or.inl ⟨!b, heH⟩) hh]
      intro x y z hv hc
      have hn : b ≠ !b := by cases b <;> simp
      exact hn ((hG y).symm.trans (hc.2.trans (hH z)))
    · have heH : H = fun _ => b := funext hH
      have heF : F = fun _ => !b := funext hF
      rw [roundRule_near_simple h H ε hε (Or.inl ⟨b, heH⟩) hh,
        roundRule_near_simple f F ε hε (Or.inl ⟨!b, heF⟩) hf]
      intro x y z hv hc
      have hn : b ≠ !b := by cases b <;> simp
      exact hn ((hH z).symm.trans ((hc.1.trans hc.2).symm.trans (hF x)))
  · have hF : simpleRule F := Or.inr ⟨i, Or.inl (funext (fun x => (hid x).1))⟩
    have hG : simpleRule G := Or.inr ⟨i, Or.inl (funext (fun x => (hid x).2.1))⟩
    have hH : simpleRule H := Or.inr ⟨i, Or.inl (funext (fun x => (hid x).2.2))⟩
    rwa [roundRule_near_simple f F ε hε hF hf, roundRule_near_simple g G ε hε hG hg,
      roundRule_near_simple h H ε hε hH hh]
  · have hF : simpleRule F := Or.inr ⟨i, Or.inr (funext (fun x => (hnot x).1))⟩
    have hG : simpleRule G := Or.inr ⟨i, Or.inr (funext (fun x => (hnot x).2.1))⟩
    have hH : simpleRule H := Or.inr ⟨i, Or.inr (funext (fun x => (hnot x).2.2))⟩
    rwa [roundRule_near_simple f F ε hε hF hf, roundRule_near_simple g G ε hε hG hg,
      roundRule_near_simple h H ε hε hH hh]

private noncomputable def roundedConstitution {k n : ℕ} (F : Constitution k n) (ε : ℝ) : Constitution k n :=
  fun σ p => roundRule (comparisonRule F p.val.1 p.val.2) ε (fun i => rankingOutcome (σ i) p)

private lemma roundedConstitution_independent {k n : ℕ} (F : Constitution k n) (ε : ℝ) :
    IndependentOfIrrelevantAlternatives (roundedConstitution F ε) := by
  intro p x y hxy
  unfold roundedConstitution
  rw [funext hxy]

private lemma rounded_orderedComparison {k n : ℕ} (F : Constitution k n) (hIIA : IndependentOfIrrelevantAlternatives F)
    (ε : ℝ) (hε : ε < 1 / 4) (a b : Fin k) (hab : a ≠ b) (σ : Profile k n) :
    orderedComparison (roundedConstitution F ε) a b σ =
      roundRule (comparisonRule F a b) ε (fun i => decide ((σ i) a < (σ i) b)) := by
  classical
  rcases lt_or_gt_of_ne hab with h | h
  · simp [orderedComparison, h, roundedConstitution, rankingOutcome]
  · simp only [orderedComparison, h, not_lt_of_ge h.le, dite_false, dite_true, roundedConstitution]
    have hr : comparisonRule F b a = fun x => !(comparisonRule F a b (fun i => !x i)) := by
      funext x
      have hh := comparisonRule_swap F hIIA a b hab (fun i => !x i)
      simpa using hh
    rw [hr, roundRule_neg_input _ ε hε]
    simp only [Bool.not_not]
    congr 1
    funext i
    have hn : (σ i) a ≠ (σ i) b := fun he => hab ((σ i).injective he)
    change (!(decide ((σ i) b < (σ i) a))) = decide ((σ i) a < (σ i) b)
    by_cases ha : (σ i) a < (σ i) b
    · simp [ha, not_lt_of_ge ha.le]
    · have hb := lt_of_le_of_ne (le_of_not_gt ha) hn.symm
      simp [ha, hb]

private lemma roundedConstitution_transitive {k n : ℕ} (F : Constitution k n) (hIIA :
    IndependentOfIrrelevantAlternatives F)
    (ε : ℝ) (hε : ε < 1 / 4)
    (htriples : ∀ a b c : Fin k, a ≠ b → b ≠ c → c ≠ a →
      TripleRuleTransitive (roundRule (comparisonRule F a b) ε)
        (roundRule (comparisonRule F b c) ε) (roundRule (comparisonRule F c a) ε)) :
    TransitiveConstitution (roundedConstitution F ε) := by
  intro σ
  apply tournament_transitive_of_no_cycle
  intro a b c hc
  have hab : a ≠ b := by
    intro h
    subst b
    exact socialPreference_irrefl _ _ hc.1
  have hbc : b ≠ c := by
    intro h
    subst c
    exact socialPreference_irrefl _ _ hc.2.1
  have hca : c ≠ a := by
    intro h
    subst c
    exact socialPreference_irrefl _ _ hc.2.2
  have hcy := htriples a b c hab hbc hca
    (fun i => decide ((σ i) a < (σ i) b))
    (fun i => decide ((σ i) b < (σ i) c))
    (fun i => decide ((σ i) c < (σ i) a))
    (fun i => rankingTriple_legal a b c hab hbc hca (σ i))
  have ha := (orderedComparison_true (roundedConstitution F ε) a b σ).mpr hc.1
  have hb := (orderedComparison_true (roundedConstitution F ε) b c σ).mpr hc.2.1
  have hh := (orderedComparison_true (roundedConstitution F ε) c a σ).mpr hc.2.2
  rw [rounded_orderedComparison F hIIA ε hε a b hab] at ha
  rw [rounded_orderedComparison F hIIA ε hε b c hbc] at hb
  rw [rounded_orderedComparison F hIIA ε hε c a hca] at hh
  exact hcy ⟨ha.trans hb.symm, hb.trans hh.symm⟩

private lemma roundedConstitution_distance {k n : ℕ} (μ : Ranking k → ℝ) (hμ : ∀ r, 0 ≤ μ r)
    (hsum : (∑ r, μ r) = 1) (hsym : ∀ r, μ (reverseRanking r) = μ r)
    (F : Constitution k n) (hIIA : IndependentOfIrrelevantAlternatives F)
    (ε : ℝ) (hε : 0 ≤ ε) :
    constitutionDistance μ F (roundedConstitution F ε) ≤ (Fintype.card (AlternativePair k) : ℝ) * ε := by
  apply (constitutionDistance_union_bound μ hμ F _).trans
  have he (p : AlternativePair k) : profileProbability μ (fun x => F x p ≠ roundedConstitution F ε x p) =
      cubeDistance (comparisonRule F p.val.1 p.val.2) (roundRule (comparisonRule F p.val.1 p.val.2) ε) := by
    classical
    have hr (σ : Profile k n) : comparisonRule F p.val.1 p.val.2 (fun i => rankingOutcome (σ i) p) = F σ p := by
      have hh := comparisonRule_evaluate F hIIA p.val.1 p.val.2 σ
      simpa [orderedComparison, p.property, rankingOutcome] using hh
    rw [profileProbability_tensor]
    unfold tensorAverage
    have hx : (fun σ : Profile k n => (∏ i, μ (σ i)) *
        (if F σ p ≠ roundedConstitution F ε σ p then (1 : ℝ) else 0)) =
      (fun σ => (∏ i, μ (σ i)) * (if comparisonRule F p.val.1 p.val.2 (fun i => rankingOutcome (σ i) p) ≠
        roundRule (comparisonRule F p.val.1 p.val.2) ε (fun i => rankingOutcome (σ i) p) then 1 else 0)) := by
      funext σ
      rw [hr]
      rfl
    rw [hx, profile_pair_expectation μ hsum hsym p
      (fun x => if comparisonRule F p.val.1 p.val.2 x ≠ roundRule (comparisonRule F p.val.1 p.val.2) ε x then 1 else 0)]
    unfold cubeDistance
    rw [cubeProbability_eq_average]
  simp only [he]
  have h := Finset.sum_le_sum (s := (Finset.univ : Finset (AlternativePair k)))
    (fun p _ => roundRule_close (comparisonRule F p.val.1 p.val.2) ε hε)
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

private lemma alternativePair_card_lt_square (k : ℕ) (hk : 1 ≤ k) :
    (Fintype.card (AlternativePair k) : ℝ) < (k : ℝ) ^ 2 := by
  have hk0 : 0 < k := by omega
  let a : Fin k := ⟨0, hk0⟩
  have h := Fintype.card_subtype_lt (α := Fin k × Fin k) (p := fun p => p.1 < p.2)
    (x := (a, a)) (lt_irrefl a)
  simp only [Fintype.card_prod, Fintype.card_fin] at h
  have hc : (Fintype.card (AlternativePair k) : ℝ) < (k * k : ℕ) := by exact_mod_cast h
  simpa only [Nat.cast_mul, pow_two] using hc

private lemma precision_scale_identity (C α ε p : ℝ) (hε : 0 < ε) :
    -(C * (3 : ℝ) ^ p) / (α * ε ^ p) = -C / (α * (ε / 3) ^ p) := by
  rw [Real.div_rpow hε.le (by norm_num)]
  have h3 : (3 : ℝ) ^ p ≠ 0 := ne_of_gt (Real.rpow_pos_of_pos (by norm_num) _)
  field_simp

/-- Quantitative Arrow stability for full-support reversal-symmetric voting laws.

Elchanan Mossel, *A Quantitative Arrow Theorem*, arXiv:0903.2574v4, Theorem 11.15.
For `0 < α`, there is a constant `C₁ > 0` such that, for every `1 ≤ k`, every voting law
`μ` that is a probability vector, is reversal-symmetric, and has attained minimum atom `β`
with `α = k! * β / 6`, every `0 < ε < 1 / 100`, every `1 ≤ n`, and every IIA constitution `F`,
if the paradox probability of `F` is below `exp (-C₁ / (α * ε ^ (3 + 1 / (2 * α ^ 2))))`,
then there is an IIA transitive constitution `G` with
`constitutionDistance μ F G < k ^ 2 * ε`.
The `constitutionDistance` bound is strict and the approximation is transitive on every profile. -/
public theorem exists_transitiveConstitution_constitutionDistance_lt (α : ℝ) (hα : 0 < α) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (k : ℕ) (_ : 1 ≤ k) (μ : Ranking k → ℝ) (β : ℝ),
        (∀ r, 0 ≤ μ r) →
        (∑ r : Ranking k, μ r) = 1 →
        (∀ r, μ (reverseRanking r) = μ r) →
        0 < β →
        (∀ r, β ≤ μ r) →
        (∃ r, μ r = β) →
        α = (k.factorial : ℝ) * β / 6 →
        ∀ (ε : ℝ), 0 < ε → ε < 1 / 100 →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (F : Constitution k n),
          IndependentOfIrrelevantAlternatives F →
          paradoxProbability μ F <
            Real.exp (-C₁ / (α * ε ^ (3 + 1 / (2 * α ^ 2)))) →
          ∃ G : Constitution k n,
            IndependentOfIrrelevantAlternatives G ∧
            TransitiveConstitution G ∧
            constitutionDistance μ F G < (k : ℝ) ^ 2 * ε := by
  classical
  by_cases hα1 : α ≤ 1 / 6
  · obtain ⟨C, hC, hmain⟩ := three_boolean_stability_exp α hα hα1
    let p : ℝ := 3 + 1 / (2 * α ^ 2)
    refine ⟨C * (3 : ℝ) ^ p, mul_pos hC (Real.rpow_pos_of_pos (by norm_num) _), ?_⟩
    intro k hk μ β hμ hsum hsym hβ hmin hminatt hscale ε hε hε1 n hn F hIIA hp
    have hεquarter : ε < 1 / 4 := by linarith
    have hεsmall : 0 < ε / 3 := by linarith
    have hεsmall1 : ε / 3 < 1 / 2 := by linarith
    have hptr : paradoxProbability μ F < Real.exp (-C / (α * (ε / 3) ^ p)) := by
      change paradoxProbability μ F < Real.exp (-(C * (3 : ℝ) ^ p) / (α * ε ^ p)) at hp
      rwa [precision_scale_identity C α ε p hε] at hp
    have htriples : ∀ a b c : Fin k, a ≠ b → b ≠ c → c ≠ a →
        TripleRuleTransitive (roundRule (comparisonRule F a b) ε)
          (roundRule (comparisonRule F b c) ε) (roundRule (comparisonRule F c a) ε) := by
      intro a b c hab hbc hca
      let ν : TripleVote → ℝ := tripleMarginal μ a b c
      have hν : ∀ v, 0 ≤ ν v := tripleMarginal_nonneg μ hμ a b c
      have hνmin : ∀ v, legalTripleVote v → α ≤ ν v := by
        intro v hv
        rw [hscale]
        exact tripleMarginal_minimum μ β hmin a b c hab hbc hca v hv
      have hνlegal : ∀ v, ¬ legalTripleVote v → ν v = 0 :=
        tripleMarginal_illegal μ a b c hab hbc hca
      have hνsum : (∑ v, ν v) = 1 := tripleMarginal_sum μ hsum a b c
      have hνsym : ∀ v, ν (reverseTripleVote v) = ν v :=
        tripleMarginal_symmetric μ hsym a b c hab hbc hca
      have hbound : booleanParadox ν (comparisonRule F a b) (comparisonRule F b c) (comparisonRule F c a) <
          Real.exp (-C / (α * (ε / 3) ^ p)) :=
        (restricted_paradox_le μ hμ F hIIA a b c hab hbc hca).trans_lt hptr
      obtain ⟨f, g, h, ht, hd⟩ := hmain (ε / 3) hεsmall hεsmall1 ν hν hνmin hνlegal hνsum hνsym
        n (comparisonRule F a b) (comparisonRule F b c) (comparisonRule F c a) hbound
      have heps : 3 * (ε / 3) = ε := by ring
      rw [heps] at hd
      have hdf : cubeDistance (comparisonRule F a b) f ≤ ε := by
        linarith [cubeDistance_nonneg (comparisonRule F b c) g, cubeDistance_nonneg (comparisonRule F c a) h]
      have hdg : cubeDistance (comparisonRule F b c) g ≤ ε := by
        linarith [cubeDistance_nonneg (comparisonRule F a b) f, cubeDistance_nonneg (comparisonRule F c a) h]
      have hdh : cubeDistance (comparisonRule F c a) h ≤ ε := by
        linarith [cubeDistance_nonneg (comparisonRule F a b) f, cubeDistance_nonneg (comparisonRule F b c) g]
      exact round_triple_transitive _ _ _ f g h ε hεquarter ht hdf hdg hdh
    refine ⟨roundedConstitution F ε, roundedConstitution_independent F ε,
      roundedConstitution_transitive F hIIA ε hεquarter htriples, ?_⟩
    exact (roundedConstitution_distance μ hμ hsum hsym F hIIA ε hε.le).trans_lt
      (mul_lt_mul_of_pos_right (alternativePair_card_lt_square k hk) hε)
  · refine ⟨1, by norm_num, ?_⟩
    intro k hk μ β hμ hsum hsym hβ hmin hminatt hscale
    exact False.elim (hα1 (minimum_atom_scaled_le μ β α hsum hmin hscale))

/-- For `0 < α`, there is a constant `C₁ > 0` such that, for every `1 ≤ k`, every voting law
`μ` that is a probability vector, is reversal-symmetric, and has attained minimum atom `β`
with `α = k! * β / 6`, every `0 < ε < 1 / 100`, every `1 ≤ n`, and every IIA constitution `F`,
a sufficiently low paradox probability, below `exp (-C₁ / (α * ε ^ (3 + 1 / (2 * α ^ 2))))`,
gives a nearby IIA social welfare function: some IIA `W` whose encoded pairwise constitution
is at `constitutionDistance` less than `k ^ 2 * ε` from `F`.
If there are at least three alternatives and the approximating function is Pareto, it is
dictatorial by Arrow's impossibility theorem. Distance is measured after encoding the social
welfare function as a pairwise constitution. -/
public theorem exists_isIIA_constitutionDistance_lt (α : ℝ) (hα : 0 < α) :
    ∃ C₁ : ℝ, 0 < C₁ ∧
      ∀ (k : ℕ) (_ : 1 ≤ k) (μ : Ranking k → ℝ) (β : ℝ),
        (∀ r, 0 ≤ μ r) →
        (∑ r : Ranking k, μ r) = 1 →
        (∀ r, μ (reverseRanking r) = μ r) →
        0 < β →
        (∀ r, β ≤ μ r) →
        (∃ r, μ r = β) →
        α = (k.factorial : ℝ) * β / 6 →
        ∀ (ε : ℝ), 0 < ε → ε < 1 / 100 →
        ∀ (n : ℕ), 1 ≤ n →
        ∀ (F : Constitution k n),
          IndependentOfIrrelevantAlternatives F →
          paradoxProbability μ F <
            Real.exp (-C₁ / (α * ε ^ (3 + 1 / (2 * α ^ 2)))) →
          ∃ W : ArrowWanted.SocialWelfareFunction (Fin k) (Fin n),
            ArrowWanted.IsIIA W ∧
            constitutionDistance μ F
              ((transitiveConstitutionEquivSocialWelfareFunction k n).symm W).1 <
                (k : ℝ) ^ 2 * ε ∧
            (3 ≤ k → ArrowWanted.IsPareto W → ArrowWanted.IsDictatorial W) := by
  obtain ⟨C₁, hC₁, h⟩ := exists_transitiveConstitution_constitutionDistance_lt α hα
  refine ⟨C₁, hC₁, ?_⟩
  intro k hk μ β hμ hsum hsym hβ hmin hminatt hscale ε hε hε' n hn F hIIA hparadox
  obtain ⟨G, hG, ht, hd⟩ :=
    h k hk μ β hμ hsum hsym hβ hmin hminatt hscale ε hε hε' n hn F hIIA hparadox
  let e := transitiveConstitutionEquivSocialWelfareFunction k n
  have hW : ArrowWanted.IsIIA (e ⟨G, ht⟩) :=
    (independentOfIrrelevantAlternatives_iff_isIIA ⟨G, ht⟩).mp hG
  refine ⟨e ⟨G, ht⟩, hW, ?_, ?_⟩
  · simpa only [e, Equiv.symm_apply_apply] using hd
  · intro hk₃ hPareto
    let _ : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    apply ArrowWanted.arrow_impossibility _ _ hPareto hW
    refine ⟨⟨0, by omega⟩, ⟨1, by omega⟩, ⟨2, by omega⟩, ?_, ?_, ?_⟩
    · exact fun he => (by decide : (0 : ℕ) ≠ 1) (congrArg Fin.val he)
    · exact fun he => (by decide : (0 : ℕ) ≠ 2) (congrArg Fin.val he)
    · exact fun he => (by decide : (1 : ℕ) ≠ 2) (congrArg Fin.val he)

end MathlibExt.GameTheory.SocialChoice.QuantitativeArrow
