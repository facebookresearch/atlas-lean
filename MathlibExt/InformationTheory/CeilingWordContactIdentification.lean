/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Ceiling contacts for real evaluation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation words. The clipping
experiment and the uniqueness test at the anchor threshold are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CeilingWordContactIdentification
open Polynomial Finset

/-- **Upper-clipped evaluation at a named real key.** The visible symbol is the
smaller of the polynomial value and the site's specified ceiling.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses polynomial messages on evaluation sites. This
real-valued clipped reader is defined here. -/
noncomputable def readout (p : ℝ[X]) (h : ℝ → ℝ) (x : ℝ) := min (p.eval x) (h x)

/-- **Opposite contact signs isolate a word at the anchor threshold.** Let
$A$ consist of all sampled keys at which the true word is strictly below the ceiling,
and use its cardinality as the degree bound. Among words up to that degree the true
word is unique exactly when at least one contact with equality has a positive value
of the anchor vanishing product and at least one has a negative value. No condition is
imposed on the number of strictly oversaturated sites. More than two contacts may occur.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan describes evaluation words. The contact-sign criterion
for a clipped real word is proved here. -/
theorem unique_iff (p : ℝ[X]) (h : ℝ → ℝ) (S : Finset ℝ) :
    let A := S.filter (fun x ↦ p.eval x<h x)
    let V := ∏ x∈A,(X-C x : ℝ[X])
    p.natDegree≤A.card →
      ((∀ q : ℝ[X],q.natDegree≤A.card → (∀ x∈S,readout p h x=readout q h x) → q=p) ↔
        (∃ x∈S,p.eval x=h x ∧ 0<V.eval x) ∧ ∃ y∈S,p.eval y=h y ∧ V.eval y<0) := by
  classical
  intro A V dp
  have van x : V.eval x=0 ↔ x∈A := by simp [V,eval_prod,Finset.prod_eq_zero_iff,sub_eq_zero]
  have dV : V.natDegree≤A.card := (natDegree_prod_le ..).trans (by simp)
  have newdeg (c : ℝ) : (p+C c*V).natDegree≤A.card :=
    (natDegree_add_le ..).trans (max_le dp ((natDegree_C_mul_le ..).trans dV))
  have test (c : ℝ) : (∀ x∈S,readout p h x=readout (p+C c*V) h x) ↔
      ∀ x∈S, h x≤p.eval x → h x≤p.eval x+c*V.eval x := by
    simp only [readout,eval_add,eval_mul,eval_C]; constructor
    · intro eq x hx ge; have k := eq x hx
      rw [min_eq_right ge] at k; exact min_eq_right_iff.mp k.symm
    · intro fit x hx; by_cases lt : p.eval x<h x
      · rw [(van x).mpr (mem_filter.mpr ⟨hx,lt⟩),mul_zero,add_zero]
      · rw [min_eq_right (by linarith),min_eq_right (fit x hx (by linarith))]
  obtain ⟨z,hz⟩ := Infinite.exists_notMem_finset A
  have vz : V.eval z≠0 := fun e ↦ hz ((van z).mp e)
  have fits c (ne : c≠0) (same : p+C c*V=p) : False := by
    have eq := congrArg (Polynomial.eval z) same; simp only [eval_add,eval_mul,eval_C] at eq
    exact (mul_ne_zero ne vz) (by linarith only [eq])
  constructor
  · intro rigid; by_contra missing; push Not at missing
    have perturb (u : ℝ) (sign : u≠0) (allowed : ∀ x∈S,p.eval x=h x → 0≤u*V.eval x) : False := by
      let slack := S.filter (fun x ↦ h x<p.eval x ∧ u*V.eval x<0)
      let room := fun x ↦ (p.eval x-h x)/(-(u*V.eval x))
      obtain ⟨t,pt,small⟩ : ∃ t : ℝ,0<t ∧ ∀ x∈slack,t≤room x := by
        by_cases some : slack.Nonempty
        · obtain ⟨x,hx,least⟩ := exists_min_image slack room some
          have e := (mem_filter.mp hx).2
          exact ⟨_,div_pos (sub_pos.mpr e.1) (neg_pos.mpr e.2),fun j hj ↦ least j hj⟩
        · exact ⟨1,by norm_num,fun x hx ↦ (some ⟨x,hx⟩).elim⟩
      apply fits (t*u) (mul_ne_zero pt.ne' sign); apply rigid _ (newdeg _); apply (test _).mpr
      intro x hx ge; by_cases contact : p.eval x=h x
      · have k := mul_nonneg pt.le (allowed x hx contact); nlinarith only [k,contact]
      by_cases neg : u*V.eval x<0
      · have hx' : x∈slack := mem_filter.mpr ⟨hx,lt_of_le_of_ne ge (Ne.symm contact),neg⟩
        have k := (le_div_iff₀ (neg_pos.mpr neg)).mp (small x hx')
        nlinarith only [k]
      · nlinarith only [mul_nonneg pt.le (le_of_not_gt neg),ge]
    by_cases has : ∃ x∈S,p.eval x=h x ∧ 0<V.eval x
    · exact perturb 1 one_ne_zero (fun y hy cy ↦ by have k := missing has y hy cy; simpa using k)
    · push Not at has; exact perturb (-1) (by norm_num) (fun y hy cy ↦ by simpa using has y hy cy)
  · rintro ⟨⟨x,hx,cx,px⟩,⟨y,hy,cy,ny⟩⟩ q dq obs
    let c := (q.eval z-p.eval z)/V.eval z
    have eq : q=p+C c*V := by
      apply eq_of_natDegree_lt_card_of_eval_eq _ _ (f := fun t : ↥(insert z A) ↦ (t:ℝ))
        Subtype.val_injective
      · rintro ⟨k,hk⟩; rw [eval_add,eval_mul,eval_C]; rcases mem_insert.mp hk with rfl|hk
        · dsimp [c]; field_simp; ring
        · obtain ⟨hs,lt⟩ := mem_filter.mp hk; have e := obs k hs
          simp only [readout,min_eq_left lt.le] at e
          rw [(van k).mpr hk,mul_zero,add_zero]; grind
      · simp only [Fintype.card_coe,card_insert_of_notMem hz]; have d := newdeg c; omega
    have check := (test c).mp (eq ▸ obs)
    have u := check x hx cx.ge; have v := check y hy cy.ge
    have zc : c=0 := by rcases lt_trichotomy c 0 with l|l|l
                        · nlinarith only [mul_neg_of_neg_of_pos l px,u,cx]
                        · exact l
                        · nlinarith only [mul_neg_of_pos_of_neg l ny,v,cy]
    simpa only [zc,C_0,zero_mul,add_zero] using eq

end MathlibExt.InformationTheory.CeilingWordContactIdentification
