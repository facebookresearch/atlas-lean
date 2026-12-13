/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Functional error at the critical evaluation radius

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan defines polynomial evaluation codes. The critical-budget
functional ambiguity, coefficient constraint and matching corrupted words are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CriticalFaultFunctionalDiameter
open Polynomial Finset

/-- **Agreement outside a bounded set of faulty evaluation keys.** The keys are a
finite set of real numbers. A received row need not itself be polynomial. Values
on its individually designated bad keys need not differ from the proposed message.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan uses evaluations for polynomial codewords. This finite
received-row consistency predicate is defined here. -/
def fits (S : Finset ℝ) (b : ℕ) (y : ℝ → ℝ) (p : ℝ[X]) :=
  ∃ F ⊆ S,F.card≤b ∧ ∀ x∈S,x∉F → y x=p.eval x

/-- **The exact ambiguity set is a union of scaled root-product intervals.** Take
$d+2b$ keys, degree at most $d$, and an absolute bound $M$ on the coefficient of
$x^d$, including zero for lower degree. A real linear functional has a given signed
difference on two messages consistent with one received row exactly when it takes
that value on a scalar times a monic product over $d$ of the keys, with scalar in
$[-2M,2M]$. This gives the greatest absolute ambiguity, attained by a shared faulty
transcript. The statement includes zero faults and degree zero.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, Construction 5.14, p. 139. Vadhan constructs polynomial evaluation codes. The functional
ambiguity and its attainable critical-budget bound under a coefficient constraint are derived
here. -/
theorem diameter (S : Finset ℝ) (d b : ℕ) (size : S.card = d + 2 * b) (M : ℝ) (pos : 0 ≤ M)
    (L : ℝ[X] →ₗ[ℝ] ℝ) :
    let V := S.powersetCard d; let G := fun T : Finset ℝ ↦ ∏ x∈T,(X-C x : ℝ[X])
    let valid := fun p : ℝ[X] ↦ p.natDegree≤d ∧ |p.coeff d|≤M
    let amb := fun z ↦ ∃ p q y,valid p ∧ valid q ∧ fits S b y p ∧ fits S b y q ∧ z=L p-L q
    let v := V.sup' (powersetCard_nonempty.mpr (by omega)) (fun T ↦ |L (G T)|)
    (∀ z,amb z ↔ ∃ T∈V,∃ h : ℝ,|h|≤2*M ∧ z=h*L (G T)) ∧
      IsGreatest {w | ∃ z,amb z ∧ w=|z|} (2*M*v) := by
  classical
  intro V G valid amb v
  have mon T : (G T).Monic := monic_prod_X_sub_C id T
  have degree T : (G T).natDegree=T.card := by
    dsimp only [G]; rw [natDegree_prod _ _ (fun x _ ↦ (monic_X_sub_C x).ne_zero)]
    simp
  have van T x (hx : x∈T) : (G T).eval x=0 := by
    dsimp only [G]; rw [eval_prod]; exact prod_eq_zero hx (by simp)
  have interval z : amb z ↔ ∃ T∈V,∃ h : ℝ,|h|≤2*M ∧ z=h*L (G T) := by
    constructor
    · rintro ⟨p,q,y,⟨dp,hp⟩,⟨dq,hq⟩,⟨F,fS,fB,f⟩,⟨H,hS,hB,g⟩,rfl⟩
      let U := F∪H; have us : U⊆S := union_subset fS hS
      have card := card_sdiff_add_card_eq_card us
      have le : U.card≤F.card+H.card := card_union_le F H
      obtain ⟨T,tS,n⟩ := exists_subset_card_eq (show d≤(S\U).card by omega)
      let h := p.coeff d-q.coeff d; let R := p-q-C h*G T
      have de : R.natDegree≤d := (natDegree_sub_le ..).trans (max_le ((natDegree_sub_le ..).trans
        (max_le dp dq)) ((natDegree_C_mul_le ..).trans (by rw [degree,n])))
      have co : (G T).coeff d=1 := by rw [←n,←degree,coeff_natDegree,mon T]
      have lead : R.coeff d=0 := by simp only [R,h,coeff_sub,coeff_C_mul,co]; ring
      have rz : R=0 := by
        by_contra ne; have deg : R.natDegree<d := by
          apply lt_of_le_of_ne de; intro eq; rw [←eq,coeff_natDegree] at lead
          exact (leadingCoeff_ne_zero.mpr ne) lead
        apply ne; apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero R (f := fun i : T ↦ (i:ℝ))
          Subtype.val_injective _ _
        · intro i; obtain ⟨hi,hU⟩ := mem_sdiff.mp (tS i.2)
          have nf : (i:ℝ)∉F := fun v ↦ hU (mem_union_left _ v)
          have nh : (i:ℝ)∉H := fun v ↦ hU (mem_union_right _ v)
          simp only [R,eval_sub,eval_mul,eval_C,van _ _ i.2,mul_zero,
            ←f _ hi nf,←g _ hi nh,sub_self]
        · rw [Fintype.card_coe,n]; exact deg
      have eq := sub_eq_zero.mp rz
      refine ⟨T,mem_powersetCard.mpr ⟨fun _ h ↦ (mem_sdiff.mp (tS h)).1,n⟩,h,?_,?_⟩
      · exact (abs_sub _ _).trans (by linarith)
      · change p-q=C h*G T at eq; rw [←map_sub,eq,←smul_eq_C_mul,map_smul]; rfl
    · rintro ⟨T,ht,h,hh,rfl⟩; obtain ⟨sub,n⟩ := mem_powersetCard.mp ht
      have rem := card_sdiff_add_card_eq_card sub
      obtain ⟨F,fS,fN⟩ := exists_subset_card_eq (show b≤(S\T).card by omega)
      let H := (S\T)\F; have k := card_sdiff_add_card_eq_card fS
      let p := C (h/2)*G T; let q := C (-(h/2))*G T
      let y := fun x ↦ if x∈F then q.eval x else p.eval x
      have co : (G T).coeff d=1 := by rw [←n,←degree,coeff_natDegree,mon T]
      have bd : |h/2|≤M := by rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]; linarith
      refine ⟨p,q,y,⟨(natDegree_C_mul_le ..).trans (by rw [degree,n]),?_⟩,
        ⟨(natDegree_C_mul_le ..).trans (by rw [degree,n]),?_⟩,?_,?_,?_⟩
      · simpa only [p,coeff_C_mul,co,mul_one] using bd
      · simpa only [q,coeff_C_mul,co,mul_one,abs_neg] using bd
      · exact ⟨F,fun x hx ↦ (mem_sdiff.mp (fS hx)).1,fN.le,fun x _ hx ↦ ite_eq_right hx⟩
      · refine ⟨H,fun x hx ↦ (mem_sdiff.mp (mem_sdiff.mp hx).1).1,by dsimp [H]; omega,?_⟩
        intro x hx no; by_cases v : x∈F
        · exact ite_eq_left v
        · have good : x∈T := by by_contra bad; exact no (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,bad⟩,v⟩)
          simp only [y,ite_eq_right v,p,q,eval_mul,van _ _ good,mul_zero]
      · dsimp only [p,q]; rw [←smul_eq_C_mul,←smul_eq_C_mul,map_smul,map_smul]
        simp only [smul_eq_mul]; ring
  refine ⟨interval,?_,?_⟩
  · obtain ⟨T,hT,top⟩ := exists_mem_eq_sup' (powersetCard_nonempty.mpr (by omega) : V.Nonempty)
        (fun T ↦ |L (G T)|)
    change v=|L (G T)| at top
    exact ⟨2*M*L (G T),(interval _).mpr ⟨T,hT,2*M,by rw [abs_of_nonneg (by positivity)],rfl⟩,
      by rw [abs_mul,abs_of_nonneg (by positivity : 0≤2*M)]; rw [top]⟩
  · rintro _ ⟨z,h,rfl⟩; obtain ⟨T,t,k,hr,rfl⟩ := (interval z).mp h
    rw [abs_mul]; exact mul_le_mul hr (le_sup' (fun T ↦ |L (G T)|) t) (abs_nonneg _) (by positivity)

end MathlibExt.InformationTheory.CriticalFaultFunctionalDiameter
