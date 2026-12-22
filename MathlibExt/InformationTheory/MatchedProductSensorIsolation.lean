/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Tactic
public import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Combinatorics.Hall.Basic

open Finset Polynomial
namespace InformationTheory.SensorDesign

variable {I S : Type*} [Fintype I] [DecidableEq I] [DecidableEq S]

/-- For real rates `p` and weights `w` on the target `none` and the rivals `some i`, and a finite
sensor set `D`, the sum over components `i` of `w i * ∏ s ∈ D, p i s`. -/
@[expose] public noncomputable def moment (p : Option I → S → ℝ) (w : Option I → ℝ)
    (D : Finset S) :=
  ∑ i, w i * ∏ s ∈ D, p i s

/-- A strictly positive probability law on the target and its rival components. -/
@[expose] public def law (w : Option I → ℝ) := (∀ i, 0 < w i) ∧ ∑ i, w i = 1

omit [DecidableEq I] [DecidableEq S] in
private theorem centered (p : Option I → S → ℝ) (w : Option I → ℝ) (c : S → ℝ)
    (h : ∀ D, moment p w D = 0) (T U : Finset S) (dis : Disjoint T U) :
    ∑ i, w i * (∏ j ∈ T, (p i j-c j)) * ∏ j ∈ U, p i j = 0 := by
  classical
  induction T using Finset.induction_on generalizing U with
  | empty => simpa [moment] using h U
  | @insert t T ht ih =>
    rw [Finset.disjoint_insert_left] at dis
    have htu : t ∉ U := dis.1
    have hti := ih (insert t U) (Finset.disjoint_insert_right.mpr ⟨ht,dis.2⟩)
    have hto := ih U dis.2
    simp only [Finset.prod_insert htu] at hti
    calc
      _ = (∑ i, w i * (∏ j ∈ T, (p i j-c j)) * (p i t * ∏ j ∈ U, p i j)) -
          c t * ∑ i, w i * (∏ j ∈ T, (p i j-c j)) * ∏ j ∈ U, p i j := by
            rw [Finset.mul_sum,← Finset.sum_sub_distrib]; apply Finset.sum_congr rfl
            intro i _; rw [Finset.prod_insert ht]; ring
      _ = 0 := by rw [hti,hto]; ring

omit [DecidableEq I] [DecidableEq S] in
private theorem matched (p : Option I → S → ℝ) (f : I → S) (inj : Function.Injective f)
    (sep : ∀ i, p none (f i) ≠ p (some i) (f i)) {u v : Option I → ℝ}
    (eq : ∀ D, moment p u D = moment p v D) : u none=v none := by
  classical
  let T := Finset.univ.image f
  let c := fun s => if h : ∃ i, f i = s then p (some h.choose) s else 0
  have cf (i) : c (f i)=p (some i) (f i) := by
    have ex : ∃ j, f j=f i := ⟨i,rfl⟩; simp only [c,dite_eq_left ex,inj ex.choose_spec]
  let w := fun i => u i-v i
  have zero D : moment p w D = 0 := by
    simpa [w,moment,sub_mul,Finset.sum_sub_distrib] using sub_eq_zero.mpr (eq D)
  have hz := centered p w c zero T ∅ (by simp)
  have kill (i : I) : ∏ j ∈ T, (p (some i) j-c j) = 0 :=
    Finset.prod_eq_zero (mem_image_of_mem f (mem_univ i)) (by rw [cf,sub_self])
  have live : ∏ j ∈ T, (p none j-c j) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr; intro s hs
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hs
    rw [cf]; exact sub_ne_zero.mpr (sep i)
  simp only [Finset.prod_empty,mul_one,Fintype.sum_option,kill,mul_zero,Finset.sum_const_zero,
    add_zero] at hz
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right live)

omit [Fintype I] in
private theorem interpolateZero (T : Finset I) (z : I → ℝ) (inj : Function.Injective z)
    {n : ℕ} (hn : n < T.card) :
    (0:ℝ)^n = ∑ i ∈ T, (Lagrange.basis T z i).eval 0 * (z i)^n := by
  have h : ((X : ℝ[X])^n).degree < T.card := by rw [degree_X_pow]; exact_mod_cast hn
  have eq := congrArg (Polynomial.eval (0:ℝ)) (Lagrange.eq_interpolate inj.injOn h)
  simpa [Lagrange.interpolate_apply,Polynomial.eval_finsetSum,mul_comm] using eq

omit [DecidableEq I] [DecidableEq S] in
private theorem splitMass (p : Option I → S → ℝ) (w : Option I → ℝ) (nw : w none ≠ 0)
    (zero : ∀ D, moment p w D = 0) : ∃ u v, law u ∧ law v ∧
    (∀ D, moment p u D=moment p v D) ∧ u none ≠ v none := by
  let h := fun i => |w i|+1
  let m := ∑ i, h i
  have hp (i) : 0 < h i := by dsimp [h]; positivity
  have mp : 0 < m := Finset.sum_pos (fun i _ => hp i) Finset.univ_nonempty
  have wz : ∑ i, w i = 0 := by simpa [moment] using zero ∅
  let u := fun i => (h i + w i)/m; let v := fun i => h i/m
  refine ⟨u,v,⟨?_,?_⟩,⟨fun i => div_pos (hp i) mp,?_⟩,?_,?_⟩
  · intro i; apply div_pos _ mp; dsimp [h]; linarith [neg_abs_le (w i)]
  · dsimp [u]; rw [← Finset.sum_div,Finset.sum_add_distrib,wz,add_zero]; exact div_self mp.ne'
  · dsimp [v]; rw [← Finset.sum_div]; exact div_self mp.ne'
  · intro D; unfold moment; simp only [u,v,div_mul_eq_mul_div,← Finset.sum_div]
    rw [show (∑ i, (h i+w i) * ∏ j ∈ D,p i j) = (∑ i,h i * ∏ j ∈ D,p i j) + moment p w D by
      simp [moment,add_mul,Finset.sum_add_distrib], zero,add_zero]
  · intro e; have eq : h none+w none=h none := (div_left_inj₀ mp.ne').mp e; exact nw (by linarith)

/-- For every rate table `p` with values in [0, 1] such that each rival's rate differs from the
target's on every sensor of its menu `t i`, any two strictly positive probability vectors `u`
and `v` on the target and the rivals with `moment p u D = moment p v D` for every finite sensor
set `D` satisfy `u none = v none`. -/
@[expose] public def isolates (t : I → Finset S) : Prop := ∀ p : Option I → S → ℝ,
  (∀ i s, p i s ∈ Set.Icc (0:ℝ) 1) → (∀ i, ∀ s ∈ t i, p none s ≠ p (some i) s) →
  ∀ u v, law u → law v → (∀ D, moment p u D=moment p v D) → u none=v none

omit [DecidableEq I] in
private theorem design (t : I → Finset S) :
    isolates t ↔
    ∀ T : Finset I, T.card ≤ (T.biUnion t).card := by
  classical
  constructor
  · contrapose!
    rintro ⟨T,ht⟩ h
    let U := T.biUnion t
    let a := Fintype.equivFin I
    let z := fun i => (((a i).val:ℝ)+1)/((Fintype.card I:ℝ)+1)
    have den : 0 < (Fintype.card I:ℝ)+1 := by positivity
    have hi : Function.Injective z := by
      intro i j e; have h' := (div_left_inj₀ den.ne').mp e
      apply a.injective; apply Fin.ext
      exact_mod_cast (show ((a i).val:ℝ)=((a j).val:ℝ) by linarith)
    have pos (i) : 0 < z i := by dsimp [z]; positivity
    have small (i) : z i ≤ 1 := by
      apply (div_le_iff₀ den).mpr
      have hl : ((a i).val:ℝ)<Fintype.card I := by exact_mod_cast (a i).isLt
      linarith
    let p : Option I → S → ℝ := fun o s => match o with
      | none => 0
      | some i => if i∈T then (if s∈U then z i else 0) else 1
    let coeff := fun i => (Lagrange.basis T z i).eval 0
    let w : Option I → ℝ := fun o => match o with
      | none => 1
      | some i => if i∈T then -coeff i else 0
    have zero (D : Finset S) : moment p w D = 0 := by
      rw [moment,Fintype.sum_option]
      have er : (∑ i, w (some i) * ∏ j ∈ D, p (some i) j) =
          -∑ i ∈ T, coeff i * ∏ j ∈ D,(if j∈U then z i else 0) := by
        calc
          _ = ∑ i ∈ T, w (some i) * ∏ j ∈ D, p (some i) j := by
            symm; apply Finset.sum_subset (Finset.subset_univ T)
            intro i _ hi'; simp [w,hi']
          _ = _ := by
            rw [← Finset.sum_neg_distrib]
            apply Finset.sum_congr rfl; intro i hi'; simp [p,w,hi']
      rw [er]
      by_cases sub : D⊆U
      · have dlt : D.card<T.card := lt_of_le_of_lt (Finset.card_le_card sub) ht
        have prod (i) : (∏ j ∈ D, (if j∈U then z i else 0))=(z i)^D.card := by
          calc
            _ = ∏ _j ∈ D, z i := Finset.prod_congr rfl fun j hj => by simp [sub hj]
            _ = _ := Finset.prod_const _
        simp only [prod, w,p,one_mul,Finset.prod_const]
        linarith [interpolateZero T z hi dlt]
      · obtain ⟨j,hj,hu⟩ := Finset.not_subset.mp sub
        have hd : D.Nonempty := ⟨j,hj⟩
        have prod (i : I) : (∏ j ∈ D, (if j∈U then z i else 0))=0 :=
          Finset.prod_eq_zero hj (by simp [hu])
        simp [p,w,prod,hd.ne_empty]
    obtain ⟨u,v,hu,hv,eq,ne⟩ := splitMass p w (by norm_num [w]) zero
    apply ne (h p ?_ ?_ u v hu hv eq)
    · intro i s; cases i with
      | none => simp [p]
      | some i =>
        by_cases hm : i ∈ T
        · by_cases hs : s ∈ U
          · simpa only [p, ite_eq_left hm, ite_eq_left hs, Set.mem_Icc] using
              And.intro (pos i).le (small i)
          · simp [p,hm,hs]
        · simp [p,hm]
    · intro i s hs; by_cases mem : i∈T
      · have hm : s∈U := Finset.mem_biUnion.mpr ⟨i,mem,hs⟩
        simpa [p,mem,hm] using (pos i).ne
      · simp [p,mem]
  · intro h p _ sep u v _ _ eq
    obtain ⟨f,hf,ht⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).mp h
    exact matched p f hf (fun i => sep i _ (ht i)) eq

/-- Give every rival the same extra sensors, disjoint from the old sensor alphabet. -/
@[expose] public def extend (t : I → Finset S) (m : ℕ) (i : I) : Finset (S ⊕ Fin m) :=
  (t i).disjSum Finset.univ

/-- Largest shortage between a group of rivals and the distinct sensors in their menus. -/
@[expose] public def gap (t : I → Finset S) :=
  (Finset.univ : Finset I).powerset.sup fun T => T.card - (T.biUnion t).card

omit [Fintype I] [DecidableEq I] in
private theorem countExt (t : I → Finset S) (m : ℕ) (T : Finset I) (ht : T.Nonempty) :
    (T.biUnion (extend t m)).card = (T.biUnion t).card + m := by
  have eq : T.biUnion (extend t m) = (T.biUnion t).disjSum (Finset.univ : Finset (Fin m)) := by
    ext j; cases j with
    | inl j => simp [extend]
    | inr j => simpa [extend] using (show ∃ i, i ∈ T from ht)
  simp [eq]

omit [DecidableEq I] in
private theorem augmented (t : I → Finset S) (m : ℕ) : isolates (extend t m) ↔ gap t ≤ m := by
  classical
  rw [design]; constructor
  · intro H
    apply Finset.sup_le
    intro T _
    rcases Finset.eq_empty_or_nonempty T with rfl | ht
    · simp
    · have hh := H T; rw [countExt t m T ht] at hh; omega
  · intro h T
    rcases Finset.eq_empty_or_nonempty T with rfl | ht
    · simp
    rw [countExt t m T ht]
    have hh : T.card - (T.biUnion t).card ≤ gap t :=
      Finset.le_sup (s := (Finset.univ : Finset I).powerset)
        (f := fun U : Finset I => U.card - (U.biUnion t).card) (by simp)
    omega

omit [DecidableEq I] in
/-- **The largest shortage of distinct sensors prices extra trials for one mixture weight.**
Each of finitely many rivals to a target component has a finite menu of binary sensors whose
known success rates differ from the target’s. Suppose some group of rivals already outnumbers
its combined menu. Give every rival the same $m$ fresh separating sensors. Conditional on the
component, sensor responses are independent. Rates may be zero or one, and weights are strictly
positive and sum to one. For every compatible rate table, joint success probabilities on all
finite sensor subsets must determine the target weight, not necessarily all the other weights.
The least $m$ guaranteeing this is positive and equals the largest excess of group size over
its number of distinct old sensors, with a negative excess counted as zero.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of 16 August 2024, Exercise II.2, p. 265, for latent mixtures, and §28.5, p. 568, for product
experiments. Proved here: the universal sensor supplement price and full-support countermodels
when the sensor supply is deficient.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf>. -/
public theorem _root_.InformationTheory.matched_product_sensor_isolation (t : I → Finset S)
    (deficient : ∃ T : Finset I, (T.biUnion t).card < T.card) :
    0 < gap t ∧ IsLeast {m : ℕ | isolates (extend t m)} (gap t) := by
  classical
  refine ⟨?_, (augmented t _).2 le_rfl, fun m hm => (augmented t m).1 hm⟩
  obtain ⟨T, h⟩ := deficient
  have hh : T.card - (T.biUnion t).card ≤ gap t :=
    Finset.le_sup (s := (Finset.univ : Finset I).powerset)
        (f := fun U : Finset I => U.card - (U.biUnion t).card) (by simp)
  omega

end InformationTheory.SensorDesign
