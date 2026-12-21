/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset
open scoped BigOperators

private noncomputable def value {n : ℕ} (A : Finset (Fin n)) (p : Fin n → ℝ) (f : ℕ → ℝ) (t : ℕ) :=
  ∑ S∈A.powerset, (∏ i∈A,if i∈S then p i else 1-p i)*f (t+S.card)

private lemma insertValue {n : ℕ} (A : Finset (Fin n)) (i : Fin n) (hi : i ∉ A) (p f t) :
    value (insert i A) p f t=(1-p i)*value A p f t+p i*value A p f (t+1) := by
  classical
  unfold value; rw [sum_powerset_insert hi]; simp_rw [mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro S hS
  · have out : i∉S := fun mem => hi (mem_powerset.mp hS mem)
    simp [prod_insert,hi,out,mul_assoc]
  · have out : i∉S := fun mem => hi (mem_powerset.mp hS mem)
    have same : (∏ j∈A,if j∈insert i S then p j else 1-p j)=(∏ j∈A,if j∈S then p j else 1-p j) := by
      apply prod_congr rfl; intro j hj; simp [(ne_of_mem_of_not_mem hj hi)]
    simp only [prod_insert hi,mem_insert_self,ite_true,same,card_insert_of_notMem out,mul_assoc,
      show t+(S.card+1)=t+1+S.card by omega]

/-- **Equal Bernoulli biases maximize every convex payoff of the total count at fixed mean.**
Let the success probabilities of independent bits lie in $[0,1]$ with prescribed average
$q$. For a real count score with nonnegative forward second differences the expected score
is at most its value under independent common bias $q$. If all second differences are
strictly positive, equality holds precisely when every bias equals $q$. Endpoints are allowed.

Source: W. Hoeffding, *On the distribution of the number of successes in independent trials*,
Ann. Math. Statist. 27(3) (1956), 713–721, doi:10.1214/aoms/1177728178, Theorem 3
(not read; unverified), for the maximization at a fixed expected count and its strict case; the
theorem locator is not verified against the paper. Related material: R. O'Donnell,
[*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1), May 2021 arXiv edition,
Exercise 8.31(a), p. 239, considers independent bits and count layers. -/
theorem equal_bias_convex_count_maximum {n : ℕ} (hn : 0 < n) (q : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (f : ℕ → ℝ) (cv : ∀ k, f k + f (k + 2) ≥ 2 * f (k + 1)) :
    let J := fun p : Fin n → ℝ => ∑ S : Finset (Fin n),(∏ i,if i∈S then p i else 1-p i)*f S.card
    let good := fun p : Fin n → ℝ => (∀ i,p i∈Set.Icc (0:ℝ) 1) ∧ (∑ i,p i)=n*q
    let equal := fun _ : Fin n => q
    (∀ p,good p → J p≤J equal) ∧
      ((∀ k,2*f (k+1)<f k+f (k+2)) → ∀ p,good p → (J p=J equal ↔ p=equal)) := by
  classical
  intro J good equal
  have eqGood : good equal := ⟨fun _ => hq,by simp [equal]⟩
  have repr p : J p=value univ p f 0 := by simp [value,J]
  have twice p (i j : Fin n) (ne : i≠j) : let A := (univ.erase i).erase j
      let a := p i; let b := p j
      J p=(1-a)*(1-b)*value A p f 0+(a+b-2*a*b)*value A p f 1+a*b*value A p f 2 := by
    intro A a b; rw [repr]; have out : i∉insert j A := by simp [A,ne]
    have decomp : (insert i (insert j A))=univ := by
      ext t; by_cases e : t=i <;> by_cases g : t=j <;> simp_all [A]
    conv_lhs => rw [←decomp]
    rw [insertValue _ i out]; simp_rw [insertValue A j (notMem_erase j _)]; dsimp only [a,b]; ring
  have sumPair (p : Fin n → ℝ) (i j : Fin n) (ne : i≠j) :
      (∑ h,p h)=(∑ h∈(univ.erase i).erase j,p h)+p j+p i := by
    rw [sum_erase_add _ _ (mem_erase.mpr ⟨ne.symm,mem_univ _⟩),sum_erase_add _ _ (mem_univ _)]
  have better p (gp : good p) (i j : Fin n) (ne : p i≠p j) :
      ∃ z,good z ∧ (∑ h,(z h)^2)<∑ h,(p h)^2 ∧ J p≤J z ∧
        ((∀ k,2*f (k+1)<f k+f (k+2)) → J p<J z) := by
    have ij : i≠j := fun eq => ne (eq ▸ rfl)
    let A := (univ.erase i).erase j; let s := (p i+p j)/2
    let z := Function.update (Function.update p i s) j s
    have zi : z i=s := by simp [z,ij]
    have zj : z j=s := by simp [z]
    have rest t (ht : t∈A) : z t=p t := by
      simp [z,ne_of_mem_erase ht,ne_of_mem_erase (mem_of_mem_erase ht)]
    have sz : s∈Set.Icc 0 1 := ⟨by dsimp [s]; linarith only [(gp.1 i).1,(gp.1 j).1],
      by dsimp [s]; linarith only [(gp.1 i).2,(gp.1 j).2]⟩
    have valid : good z := by
      constructor
      · intro h; by_cases e : h=i <;> by_cases g : h=j <;> simp_all [z,gp.1]
      · rw [←gp.2,sumPair z i j ij,sumPair p i j ij,zi,zj,sum_congr rfl rest]; dsimp only [s]; ring
    have smaller : (∑ h,(z h)^2)<∑ h,(p h)^2 := by
      rw [sumPair (fun h => (z h)^2) i j ij,sumPair (fun h => (p h)^2) i j ij,zi,zj,
        sum_congr rfl (fun h ht => congrArg (·^2) (rest h ht))]
      dsimp only [s]; nlinarith only [sq_pos_of_ne_zero (sub_ne_zero.mpr ne)]
    have unchanged t : value A z f t=value A p f t := by
      unfold value; apply sum_congr rfl; intro S _
      congr 1; apply prod_congr rfl; intro h ht; rw [rest h ht]
    let d := value A p f 0+value A p f 2-2*value A p f 1
    have eq : J z-J p=(p i-p j)^2/4*d := by
      rw [twice z i j ij,twice p i j ij,zi,zj]
      simp_rw [show ∀ t,value ((univ.erase i).erase j) z f t=value A p f t from unchanged]
      dsimp only [s,d,A]; ring
    let wt := fun S : Finset (Fin n) => ∏ h∈A,if h∈S then p h else 1-p h
    have form : d=∑ S∈A.powerset,wt S*(f S.card+f (S.card+2)-2*f (S.card+1)) := by
      dsimp only [d,value,wt]; rw [mul_sum,←sum_add_distrib,←sum_sub_distrib]
      apply sum_congr rfl; intro S _
      simp only [zero_add,Nat.add_comm 2 S.card,Nat.add_comm 1 S.card]; ring
    have nn S : 0≤wt S := prod_nonneg fun h _ => by
      split_ifs <;> first | exact (gp.1 h).1 | exact sub_nonneg.mpr (gp.1 h).2
    have d0 : 0≤d := form ▸ sum_nonneg (fun S _ => mul_nonneg (nn S) (sub_nonneg.mpr (cv _)))
    refine ⟨z,valid,smaller,sub_nonneg.mp
      (eq ▸ mul_nonneg (div_nonneg (sq_nonneg _) (by norm_num)) d0),?_⟩
    intro strict; let S := A.filter fun h => p h≠0
    have active : 0<wt S := prod_pos fun h hh => by
      by_cases e : p h=0
      · simp [S,hh,e]
      · simp [S,hh,e,lt_of_le_of_ne (gp.1 h).1 (Ne.symm e)]
    have dp : 0<d := form ▸ sum_pos' (fun T _ => mul_nonneg (nn T) (sub_nonneg.mpr (cv _)))
      ⟨S,mem_powerset.mpr (filter_subset _ _),mul_pos active (sub_pos.mpr (strict _))⟩
    exact sub_pos.mp (eq ▸ mul_pos (div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ne))
      (by norm_num)) dp)
  let G := {p | good p}; have continuousJ : Continuous J := by
    apply continuous_finsetSum; intro S _; apply Continuous.mul _ continuous_const
    apply continuous_finsetProd; intro i _
    by_cases h : i∈S <;> simp only [h,ite_true,ite_false] <;> fun_prop
  have compact : IsCompact G := by
    have box := isCompact_pi_infinite (fun _ : Fin n => isCompact_Icc (a := (0:ℝ)) (b := 1))
    exact box.inter_right (isClosed_eq (by fun_prop : Continuous (fun p : Fin n → ℝ => ∑ i,p i))
      continuous_const)
  obtain ⟨p,gp,mx⟩ := compact.exists_isMaxOn ⟨equal,eqGood⟩ continuousJ.continuousOn
  let H := G∩{z | J z=J p}
  have ch : IsCompact H := compact.inter_right (isClosed_eq continuousJ continuous_const)
  obtain ⟨u,gu,small⟩ := ch.exists_isMinOn ⟨p,gp,rfl⟩
    (by fun_prop : ContinuousOn (fun z : Fin n → ℝ => ∑ i,(z i)^2) H)
  have unique v (valid : good v) (same : ∀ i j,v i=v j) : v=equal := by
    funext i; have e := valid.2; rw [sum_congr rfl (fun j _ => same j i)] at e
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at e
    exact mul_left_cancel₀ (Nat.cast_pos.mpr hn).ne' e
  have ue : u=equal := unique u gu.1 (fun i j => by
    by_contra ne; obtain ⟨z,zg,lt,le,_⟩ := better u gu.1 i j ne
    have zH : z∈H := ⟨zg,le_antisymm (mx zg) (gu.2 ▸ le)⟩; exact lt.not_ge (small zH))
  have maxEq : J equal=J p := ue ▸ gu.2
  refine ⟨fun v valid => (mx valid).trans_eq maxEq.symm,?_⟩; intro strict v valid; constructor
  · intro e; apply unique v valid; intro i j; by_contra ne
    obtain ⟨z,zg,_,_,gt⟩ := better v valid i j ne
    exact (gt strict).not_ge ((mx zg).trans_eq (maxEq.symm.trans e.symm))
  · rintro rfl; rfl

end MathlibExt.Probability
