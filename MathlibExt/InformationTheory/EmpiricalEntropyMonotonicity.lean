/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Data.Fintype.Pi
public import MathlibExt.InformationTheory.MethodOfTypes
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

namespace InformationTheory
open Real Finset MathlibExt.InformationTheory.MethodOfTypes
variable {A : Type*} [Fintype A] [DecidableEq A]

private def N {n : ℕ} (w : Fin n → A) (a : A) : ℝ := ∑ i, if w i=a then 1 else 0
private noncomputable def hword {n : ℕ} (w : Fin n → A) := ∑ a,negMulLog (N w a / (n:ℝ))
private def wt (p : A → ℝ) {n : ℕ} (w : Fin n → A) := ∏ i,p (w i)

private lemma deletion {n : ℕ} (hn : 0 < n) (w : Fin (n + 1) → A) :
    (∑ j : Fin (n + 1), hword (j.removeNth w))/((n:ℝ)+1) ≤ hword w ∧
      ((∃ i j,w i≠w j) → (∑ j : Fin (n + 1),hword (j.removeNth w))/((n:ℝ)+1) < hword w) := by
  classical
  let m : ℝ := (n:ℝ)+1
  have hN : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm : 0 < m := by dsimp [m];positivity
  let f := fun (a : A) (j : Fin (n + 1)) => N (j.removeNth w) a/(n:ℝ)
  have ncut (a : A) (j : Fin (n + 1)) : N (j.removeNth w) a = N w a-(if w j=a then 1 else 0) := by
    have eq := Fin.sum_univ_succAbove (fun i => if w i=a then (1:ℝ) else 0) j
    change (∑ i, if w (j.succAbove i)=a then (1:ℝ) else 0) = _;dsimp only [N];linarith only [eq]
  have sumcut a : (∑ j : Fin (n + 1), N (j.removeNth w) a) = (n:ℝ)*N w a := by
    simp only [ncut,sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
    change ((n:ℝ)+1)*N w a-N w a=_;ring
  have ave a : (∑ j, m⁻¹ • f a j) = N w a/m := by
    simp only [smul_eq_mul,f,←mul_sum,←sum_div,sumcut];field_simp
  have unit : (∑ _j : Fin (n + 1),m⁻¹)=1 := by simp [nsmul_eq_mul,m,hm.ne']
  have non a j : f a j ∈ Set.Ici (0:ℝ) :=
    div_nonneg (sum_nonneg fun i _ => by split_ifs <;> norm_num) hN.le
  let g := fun a => ∑ j, m⁻¹ * negMulLog (f a j)
  have low a : g a ≤ negMulLog (N w a/m) := by
    rw [←ave]
    exact concaveOn_negMulLog.le_map_sum (fun _ _ => (inv_pos.mpr hm).le) unit (fun i _ => non a i)
  have left : (∑ j : Fin (n + 1), hword (j.removeNth w))/m = ∑ a,g a := by
    dsimp only [g,hword,f];rw [sum_comm];simp only [div_eq_inv_mul, mul_sum]
  change _ /m ≤ _ ∧ _;rw [left];have right : hword w = ∑ a,negMulLog (N w a/m) := by simp [hword,m]
  rw [right];refine ⟨sum_le_sum (fun a _ => low a),?_⟩
  rintro ⟨i,j,ne⟩;apply sum_lt_sum (fun a _ => low a);refine ⟨w i,mem_univ _,?_⟩
  rw [←ave]
  apply strictConcaveOn_negMulLog.lt_map_sum (fun _ _ => inv_pos.mpr hm) unit (fun k _ => non _ k)
  refine ⟨i,mem_univ _,j,mem_univ _,?_⟩;dsimp only [f];rw [ncut,ncut]
  simp only [ite_true,ite_eq_right (Ne.symm ne),sub_zero];intro eq
  have h := (div_left_inj₀ hN.ne').mp eq;linarith

private lemma del_mean (p : A → ℝ) (pn : ∑ a, p a = 1) (n : ℕ) (j : Fin (n + 1)) :
    (∑ w : Fin (n + 1) → A, wt p w*hword (j.removeNth w)) = ∑ v : Fin n → A,wt p v*hword v := by
  rw [← (j.insertNthEquiv (fun _ => A)).sum_comp (fun w => wt p w*hword (j.removeNth w)),
    Fintype.sum_prod_type]
  have prob (x : A) (v : Fin n → A) : wt p (j.insertNth x v)=p x*wt p v := by
    unfold wt;rw [Fin.prod_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  simp only [Fin.insertNthEquiv_apply,Fin.removeNth_insertNth,prob,mul_assoc,
    ←mul_sum,←sum_mul,pn,one_mul]

omit [Fintype A] in
private lemma empirical_seqType_eq {n : ℕ} (w : Fin n → A) (a : A) :
    empirical (seqType w) a = N w a / (n:ℝ) := by
  rw [empirical, count_seqType, Fintype.card_subtype]
  simp [N, Finset.sum_boole]

/-- **Expected plug-in entropy.** For a weight function `p` on a finite alphabet and a sample
size `n`, the sum over all words `w` of length `n` of `∏ᵢ p (wᵢ)` times the Shannon entropy in
nats of the empirical distribution of `w`, that is, `∑ₐ negMulLog (empirical (seqType w) a)`,
where `empirical (seqType w) a` is the number of positions of `w` holding `a`, divided by `n`;
unobserved letters contribute `negMulLog 0 = 0`. When `p` is a probability vector, this is the
expected plug-in entropy of `n` independent draws from `p`. For `n = 0` it is `0`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.4, pp. 251–252.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
@[expose] public noncomputable def expectedEmpiricalEntropy (p : A → ℝ) (n : ℕ) : ℝ :=
  ∑ w : Fin n → A, (∏ i, p (w i)) * ∑ a, negMulLog (empirical (seqType w) a)

private lemma expectedEmpiricalEntropy_eq (p : A → ℝ) (n : ℕ) :
    expectedEmpiricalEntropy p n = ∑ w : Fin n → A, wt p w * hword w := by
  simp only [expectedEmpiricalEntropy, hword, wt, empirical_seqType_eq]

-- The proof compares each longer word to all of its single-deletion subwords, before averaging
-- over words.
/-- **The expected plug-in entropy increases strictly with sample size for a nonconstant source.**
Let `p` be a probability vector on a finite alphabet (nonnegative entries summing to `1`), and
let `expectedEmpiricalEntropy p n` be the expected Shannon entropy in nats of the empirical
distribution of `n` independent draws from `p`. For sample sizes `n ≥ 1` it is monotone in `n`,
and it is strictly increasing in `n ≥ 1` if two different letters have positive mass under `p`.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §13.4, (13.21) and Lemma 13.2, pp. 251–252, analyze the bias and its
first-order asymptotic through the empirical divergence. Finite-sample monotonicity and the
strict increase under nondegeneracy are derived here, without requiring full support.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem empirical_entropy_monotonicity (p : A → ℝ) (hp : ∀ a, 0 ≤ p a) (pn : ∑ a, p a = 1) :
    Monotone (fun n : ℕ => expectedEmpiricalEntropy p (n + 1)) ∧
      ((∃ a b, a≠b ∧ 0<p a ∧ 0<p b) →
        StrictMono (fun n : ℕ => expectedEmpiricalEntropy p (n + 1))) := by
  classical
  let E := fun n : ℕ => ∑ w : Fin n → A, wt p w * hword w
  suffices h : Monotone (fun n : ℕ => E (n + 1)) ∧
      ((∃ a b, a≠b ∧ 0<p a ∧ 0<p b) → StrictMono (fun n : ℕ => E (n + 1))) by
    simpa only [E, ← expectedEmpiricalEntropy_eq] using h
  have step (n : ℕ) (hn : 0 < n) : E n ≤ E (n + 1) ∧
      ((∃ a b, a≠b ∧ 0<p a ∧ 0<p b) → E n < E (n + 1)) := by
    let L := fun w : Fin (n + 1) → A => (∑ j : Fin (n + 1),hword (j.removeNth w))/((n:ℝ)+1)
    have eq : E n=∑ w : Fin (n + 1) → A, wt p w*L w := by
      dsimp only [L];simp only [←mul_div_assoc, mul_sum,←sum_div];rw [sum_comm]
      simp only [del_mean p pn,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      change E n=(((n:ℝ)+1)*E n)/((n:ℝ)+1);field_simp
    have weak (w : Fin (n + 1) → A) : wt p w*L w ≤ wt p w*hword w :=
      mul_le_mul_of_nonneg_left (deletion hn w).1 (prod_nonneg (fun i _ => hp (w i)))
    have En : E (n + 1)=∑ w : Fin (n + 1) → A,wt p w*hword w := rfl
    rw [eq,En];refine ⟨sum_le_sum (fun w _ => weak w),?_⟩
    rintro ⟨a,b,ne,pa,pb⟩;let w : Fin (n + 1) → A := fun i => if i.val=0 then a else b
    have pos : 0 < wt p w := prod_pos fun i _ => by dsimp only [w];split_ifs <;> assumption
    apply sum_lt_sum (fun z _ => weak z)
    refine ⟨w,mem_univ _,mul_lt_mul_of_pos_left ((deletion hn w).2 ?_) pos⟩
    exact ⟨0,Fin.last n,by simpa [w,Nat.ne_of_gt hn] using ne⟩
  exact ⟨monotone_nat_of_le_succ (fun n => (step _ (Nat.succ_pos n)).1),fun h =>
    strictMono_nat_of_lt_succ fun n => (step _ (Nat.succ_pos n)).2 h⟩

end InformationTheory
