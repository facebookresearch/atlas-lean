/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Blind coefficients in compressed dilation words

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3 and Construction 5.23, pp. 139–140 and 148. Vadhan
uses univariate root counts for evaluation words and groups neighboring multiplicative evaluations
into symbols. Compression by a bank of weighted dilations and its exact alias count are proved
here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CompressedDilationWordAliases
open Finset Polynomial
variable {F R J : Type*} [Field F] [DecidableEq F] [Fintype J]

/-- **Compressed dilation sample.** At one site evaluate a coefficient word at each
specified multiple of the site, then aggregate those samples with a row of known filter weights.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3 and Construction 5.23, pp. 139–140 and 148. Vadhan
groups multiplicative evaluations into symbols. The weighted filter output is defined here. -/
def sample {d : ℕ} (s : J → F) (w : R → J → F) (m : Fin d → F) (r : R) (x : F) :=
  ∑ j,w r j*(∑ i,m i*(s j*x)^i.val)

/-- **Visible coefficients and exact alias multiplicity.** Over a finite field,
use any finite bank of weighted dilation filters on more than $d-1$ distinct field sites
for coefficient vectors of length $d$. Exponent $i$ is blind when all filters have zero
response there. Equal words are exactly those agreeing outside the blind set, and its
cardinality fixes the size of every alias class. Two nonaliases agree at fewer than $d$
sites, counting a site only when the whole bank agrees. Length zero also permits an empty site
set. The dilation factors need not be distinct or invertible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.1, univariate root bound, pp. 13–14; §5.1.3 and Construction 5.23, pp. 139–140 and 148. Vadhan
bounds distances by counting roots and uses grouped evaluations. The filter response, exact alias
multiplicity and separation of compressed words are proved here. -/
theorem aliases [Fintype F] [Fintype R] (d : ℕ) (s : J → F) (w : R → J → F)
    (S : Finset F) (enough : d ≤ S.card) (m : Fin d → F) :
    let gain := fun (r : R) (i : Fin d) ↦ ∑ j,w r j*(s j)^i.val
    let blind := univ.filter (fun i ↦ ∀ r,gain r i=0)
    let agree := fun (t : Fin d → F) ↦ S.filter (fun x ↦ ∀ r,sample s w t r x=sample s w m r x)
    (∀ t,agree t=S ↔ ∀ i,i ∉ blind → t i=m i) ∧
      (∀ t,(∃ i,i ∉ blind ∧ t i≠m i) → (agree t).card<d) ∧
      (univ.filter (fun t ↦ agree t=S)).card=Fintype.card F^blind.card := by
  classical
  intro gain blind agree; let P := fun (t : Fin d → F) r ↦ ∑ i,C (t i*gain r i)*X^i.val
  have ev t r x : (P t r).eval x=sample s w t r x := by
    dsimp [P,sample,gain]
    simp_rw [eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X,mul_pow,mul_sum,sum_mul];
    rw [sum_comm]; apply sum_congr rfl; intro i _; exact sum_congr rfl (fun j _ ↦ by ring)
  have coeff t r (i : Fin d) : (P t r).coeff i.val=t i*gain r i := by
    dsimp [P]; simp_rw [finsetSum_coeff,coeff_C_mul_X_pow]; simp [Fin.val_eq_val]
  have high t r k (hk : d≤k) : (P t r).coeff k=0 := by
    dsimp [P]; simp_rw [finsetSum_coeff,coeff_C_mul_X_pow]; apply sum_eq_zero; intro i _
    exact ite_eq_right (by have hi := i.isLt; omega)
  have bound t (bad : ∃ i,i ∉ blind ∧ t i≠m i) : (agree t).card<d := by
    obtain ⟨i,vis,neq⟩ := bad; have ex : ∃ r,gain r i≠0 := by simpa [blind] using vis
    obtain ⟨r,hr⟩ := ex; let D := P t r-P m r
    have nz : D≠0 := by
      intro eq; have h := congrArg (fun p : F[X] ↦ p.coeff i.val) eq
      change (P t r-P m r).coeff i.val=(0 : F[X]).coeff i.val at h
      rw [coeff_sub,coeff,coeff,coeff_zero] at h
      exact neq (mul_right_cancel₀ hr (sub_eq_zero.mp h))
    have roots : (agree t).val ⊆ D.roots := by
      intro x hx; apply (mem_roots nz).mpr; change (P t r-P m r).eval x=0
      rw [eval_sub,ev,ev,(mem_filter.mp hx).2 r,sub_self]
    apply (card_le_degree_of_subset_roots roots).trans_lt
    by_contra! h; have zero : D.coeff D.natDegree=0 := by
      change (P t r-P m r).coeff D.natDegree=0; rw [coeff_sub,high _ _ _ h,high _ _ _ h,sub_self]
    exact (leadingCoeff_ne_zero.mpr nz) (coeff_natDegree.symm.trans zero)
  have char t : agree t=S ↔ ∀ i,i ∉ blind → t i=m i := by
    constructor
    · intro eq i vis; by_contra ne; have h := bound t ⟨i,vis,ne⟩; rw [eq] at h; omega
    · intro fix; apply filter_eq_self.mpr; intro x _ r; rw [← ev,← ev]; congr 1
      apply sum_congr rfl; intro i _; by_cases h : i∈blind
      · have g := (mem_filter.mp h).2 r; simp [g]
      · rw [fix i h]
  let A := univ.filter (fun t ↦ agree t=S)
  let E : A ≃ (↥blind → F) := {
    toFun := fun t i ↦ t.val i.val
    invFun := fun f ↦ ⟨fun i ↦ if h : i∈blind then f ⟨i,h⟩ else m i,
      mem_filter.mpr ⟨mem_univ _,(char _).mpr (fun i h ↦ dite_eq_right h)⟩⟩
    left_inv := by
      intro t; apply Subtype.ext; funext i
      change (if _ : i∈blind then t.val i else m i)=_
      split_ifs with h; · rfl
      exact ((char _).mp (mem_filter.mp t.property).2 i h).symm
    right_inv := by intro f; funext i; simp [i.property] }
  refine ⟨char,bound,?_⟩; change A.card=_; simpa using Fintype.card_congr E

end MathlibExt.InformationTheory.CompressedDilationWordAliases
