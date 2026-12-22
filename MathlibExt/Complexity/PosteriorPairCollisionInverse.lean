/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

/-- **Two conditioned pair-collision panels identify a nonuniform Dirichlet urn.**
After one or two copies of a specified label, report only the chance that the next
two draws match one another, irrespective of their label. The second draw reinforces
the first by one. If two initial shape masses differ, comparing these readings over
all prefix labels determines the full shape vector, including its total. No frequency
for the conditioning prefixes themselves is supplied.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Exercise 1.23(b), p. 38, asks for a squared-density expression for pair
collisions on the cube. Identification of the Dirichlet shape vector by comparing predictive
pair collisions after two prefix lengths is proved here. -/
theorem posterior_pair_collision_inverse {I : Type*} [Fintype I] [DecidableEq I]
    (p q : I → ℝ) (pp : ∀ i, 0 < p i) (pq : ∀ i, 0 < q i) (a b : I) (ne : p a ≠ p b) :
    let S := fun (v : I → ℝ) => ∑ i,v i
    let R := fun v (k : ℝ) (j : I) => ∑ i,let u := v i+if i=j then k else 0
      (u/(S v+k))*((u+1)/(S v+k+1))
    (∀ j,R p 1 j=R q 1 j ∧ R p 2 j=R q 2 j) ↔ p=q := by
  classical
  intro S R
  have sp : 0<S p := sum_pos (fun i _ => pp i) ⟨a,mem_univ _⟩
  have sq : 0<S q := sum_pos (fun i _ => pq i) ⟨a,mem_univ _⟩
  have form v k j (hv : 0<S v) (hk : 0<k) :
      R v k j*((S v+k)*(S v+k+1))=(∑ i,v i*(v i+1))+2*k*v j+k*(k+1) := by
    dsimp only [R]; rw [sum_mul]; let d := S v+k; have pD : 0<d := add_pos hv hk
    have point i : (v i+if i=j then k else 0)/(S v+k)*
        ((v i+(if i=j then k else 0)+1)/(S v+k+1))*((S v+k)*(S v+k+1)) =
        v i*(v i+1)+(if i=j then 2*k*v j+k*(k+1) else 0) := by
      have h1 : S v+k≠0 := pD.ne'; have h2 : S v+k+1≠0 := (add_pos pD one_pos).ne'
      by_cases h : i=j <;> simp only [h,ite_true,ite_false] <;>
        field_simp <;> first | subst i; ring | ring
    simp_rw [point]; rw [sum_add_distrib]; simp; ring
  constructor
  · intro z
    have diff k i j (hk : 0<k) (eq : ∀ l,R p k l=R q k l) :
        (p i-p j)*((S q+k)*(S q+k+1))=(q i-q j)*((S p+k)*(S p+k+1)) := by
      have hp := form p k i sp hk; have hp' := form p k j sp hk
      have hq := form q k i sq hk; have hq' := form q k j sq hk
      rw [eq i] at hp; rw [eq j] at hp'
      apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2:ℝ)≠0) hk.ne')
      linear_combination ((S p+k)*(S p+k+1))*(hq-hq')-((S q+k)*(S q+k+1))*(hp-hp')
    have d i j := diff 1 i j (by norm_num) (fun l => (z l).1)
    have e := diff 2 a b (by norm_num) (fun l => (z l).2)
    have eq : S p=S q := by
      have n : (p a-p b)*(S q+2)*(S p+2)*(S p-S q)=0 := by
        linear_combination -((S p+2)*(S p+3)*(d a b)-(S p+1)*(S p+2)*e)/2
      exact sub_eq_zero.mp ((mul_eq_zero.mp n).resolve_left (by
        exact mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr ne) (by linarith only [sq]))
          (by linarith only [sp])))
    have same i : p i-p a=q i-q a := by
      have h := d i a; rw [eq] at h
      exact mul_right_cancel₀ (mul_ne_zero (by linarith only [sq]) (by linarith only [sq])) h
    have all i : p i=q i+(p a-q a) := by linarith only [same i]
    have h := sum_congr (s₁ := univ) rfl (fun i _ => all i); rw [sum_add_distrib] at h
    dsimp only [S] at eq
    have c : (∑ _ : I,(p a-q a))=0 := by linarith only [h,eq]
    rw [sum_const,nsmul_eq_mul] at c; have : Nonempty I := ⟨a⟩
    have sameA := (mul_eq_zero.mp c).resolve_left (by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card I ≠ 0))
    funext i; linarith only [same i,sameA]
  · rintro rfl; exact fun _ => ⟨rfl,rfl⟩

end MathlibExt.Probability
