/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-!
# Robust insertion in a two-type witness scan

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan assigns each satisfying input to its first satisfied
clause. The latent-type sequential-cost model and minimax randomization over insertion positions
are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.LatentClauseInsertionRegret
open Finset

/-- **Excess work from postponing a distinguished check past $k$ ordinary clauses.**
Conditional on the persistent type, each preceding ordinary check fails independently
with probability $a$ or $b$. A single adjacent exchange costs $u>0$ in the first type
and saves $v>0$ in the second if reached. Terms independent of the insertion point
are subtracted; $p$ is the prior probability of the first type.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan charges a satisfying input to its earliest
satisfied clause. This two-type insertion-cost model is defined here. -/
noncomputable def cost (a b u v p : ℝ) (k : ℕ) := ∑ j∈range k,(p*u*a^j-(1-p)*v*b^j)

/-- **A crossing of adjacent endpoint regrets fixes the unique minimax insertion lottery.**
The first type has strictly larger survival $0<b<a<1$, and the two swap costs are
positive. Consider positions zero through $n$ and an uncertain prior between $l,h$.
At each endpoint subtract its own optimal excess work. Suppose the swap at $k$
is profitable under $l$ and costly under $h$. At positions $k,k+1$ assume
the difference of high-prior minus low-prior regret crosses strictly from negative
to positive. Then the displayed coin is the unique minimizer over all mixed insertion
positions of the worst endpoint regret. Endpoints suffice for the whole prior band:
excess work relative to *any* fixed insertion is affine in the prior.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, first satisfied clause, p. 30. Vadhan describes the first satisfied witness in a clause
ordering. The minimax insertion lottery and exclusion of nonadjacent minimizers are derived here.
-/
theorem optimal (a b u v l h : ℝ) (n k : ℕ) (rates : 0 < b ∧ b < a ∧ a < 1)
    (fees : 0 < u ∧ 0 < v) (prior : 0 < l ∧ l < h ∧ h < 1) (room : k < n) :
    let C := cost a b u v; let S := range (n+1)
    let low := S.inf' (nonempty_range_iff.mpr (by omega)) (C l)
    let high := S.inf' (nonempty_range_iff.mpr (by omega)) (C h)
    let L := fun i ↦ C l i-low; let H := fun i ↦ C h i-high
    let diff := fun i ↦ H i-L i; let t := -diff k/(diff (k+1)-diff k)
    let law := fun p : ℕ → ℝ ↦ (∀ i∈S,0≤p i) ∧ (∑ i∈S,p i)=1
    let risk := fun p ↦ max (∑ i∈S,p i*L i) (∑ i∈S,p i*H i)
    C l (k+1)<C l k → C h k<C h (k+1) → diff k<0 → 0<diff (k+1) →
      let opt := fun i ↦ if i=k then 1-t else if i=k+1 then t else 0
      law opt ∧ (∀ p,law p → risk opt≤risk p ∧ (risk opt=risk p ↔ ∀ i∈S,p i=opt i)) := by
  classical
  intro C S low high L H diff t law risk down upH neg pos opt
  obtain ⟨pb,ba,_⟩ := rates; obtain ⟨pu,pv⟩ := fees; obtain ⟨pl,lh,hl⟩ := prior
  have den : 0<diff (k+1)-diff k := by linarith
  have pt : 0<t := div_pos (by linarith) den
  have lt : t<1 := (div_lt_one den).mpr (by linarith)
  have tk : t*(diff (k+1)-diff k)= -diff k := div_mul_cancel₀ _ den.ne'
  let step := fun p i ↦ p*u*a^i-(1-p)*v*b^i
  have suc p i : C p (i+1)=C p i+step p i := sum_range_succ ..
  have order p (pp : 0<p) i j (ij : i<j) : step p i/b^i<step p j/b^j := by
    have one s : step p s/b^s=p*u*(a/b)^s-(1-p)*v := by dsimp [step]; rw [div_pow]; field_simp
    rw [one,one]; apply sub_lt_sub_right; apply mul_lt_mul_of_pos_left _ (mul_pos pp pu)
    exact pow_right_strictMono₀ ((one_lt_div pb).mpr ba) ij
  have sl : step l k<0 := by rw [suc] at down; linarith
  have sh : 0<step h k := by rw [suc] at upH; linarith
  let w := -step l k/(step h k-step l k)
  have dd : 0<step h k-step l k := by linarith
  have pw : 0<w := div_pos (by linarith) dd; have ww : w<1 := (div_lt_one dd).mpr (by linarith)
  have mix0 : (1-w)*step l k+w*step h k=0 := by
    have eq := div_mul_cancel₀ (-step l k) dd.ne'
    dsimp only [w]
    linear_combination eq
  let mix := fun i ↦ (1-w)*L i+w*H i
  let pstar := (1-w)*l+w*h
  have sp : 0<pstar ∧ pstar<1 := by
    dsimp [pstar]
    constructor <;> nlinarith [mul_pos pw (sub_pos.mpr lh),
        mul_pos (sub_pos.mpr ww) (sub_pos.mpr lh)]
  have up i : mix (i+1)=mix i+step pstar i := by
    dsimp only [mix,H,L,step,pstar]
    rw [suc,suc]
    dsimp only [step]
    ring
  have zero : step pstar k=0 := by dsimp only [pstar,step] at *; linear_combination mix0
  have flat : mix (k+1)=mix k := by rw [up,zero,add_zero]
  have floor i : mix k≤mix i ∧ (mix k=mix i → i=k ∨ i=k+1) := by
    have left j (lt : j<k) : step pstar j<0 := by
      have e := order pstar sp.1 j k lt; rw [zero,zero_div] at e
      exact neg_of_div_neg_left e (pow_pos pb j).le
    have right j (lt : k<j) : 0<step pstar j := by
      have e := order pstar sp.1 k j lt; rw [zero,zero_div] at e
      simpa using (lt_div_iff₀ (pow_pos pb j)).mp e
    have strictL (s : ℕ) (l : i<s) (u : s≤k) : mix s<mix i := by
      induction s with
      | zero => omega
      | succ s ih =>
        rw [up]; have z := left s (by omega); rcases lt_or_eq_of_le (show i≤s by omega) with v|rfl
        · linarith only [ih v (by omega),z]
        · linarith
    have strictR (s : ℕ) (l : k+1<s) : mix k<mix s := by
      induction s with
      | zero => omega
      | succ s ih =>
        rw [up]; have z := right s (by omega); rcases lt_or_eq_of_le (show k+1≤s by omega) with v|v
        · linarith only [ih v,z]
        · rw [←v,flat]; rw [←v] at z; linarith
    rcases lt_trichotomy i k with l|rfl|l
    · have z := strictL k l le_rfl; exact ⟨z.le,fun h ↦ (z.ne h).elim⟩
    · exact ⟨le_rfl,fun _ ↦ .inl rfl⟩
    · rcases lt_or_eq_of_le (show k+1 ≤ i by omega) with v|v
      · have z := strictR i v; exact ⟨z.le,fun e ↦ (z.ne e).elim⟩
      · exact ⟨v ▸ flat.ge,fun _ ↦ .inr v.symm⟩
  have ks : k∈S := mem_range.mpr (by omega); have js : k+1∈S := mem_range.mpr (by omega)
  have split (f : ℕ → ℝ) : (∑ i∈S,opt i*f i)=(1-t)*f k+t*f (k+1) := by
    have row i : opt i*f i=(if i=k then (1-t)*f k else 0)+(if i=k+1 then t*f (k+1) else 0) := by
      by_cases a : i=k <;> by_cases b : i=k+1 <;> simp_all [opt]
    simp [row,sum_add_distrib,ks,js]
  have unit : law opt := by
    refine ⟨?_,?_⟩
    · intro i _; dsimp [opt]; split_ifs <;> linarith
    · have z := split (fun _ ↦ 1); simp only [mul_one] at z; linarith
  have eq : (∑ i∈S,opt i*L i)=∑ i∈S,opt i*H i := by
    rw [split,split]
    dsimp only [diff] at tk
    linear_combination -tk
  have val : risk opt=mix k := by
    dsimp only [risk]; rw [←eq,max_self]; have z := split mix; rw [flat] at z
    dsimp only [mix] at z; simp_rw [mul_add,mul_left_comm (opt _),sum_add_distrib,←mul_sum] at z
    rw [←eq] at z; linear_combination z
  refine ⟨unit,?_⟩; intro p can
  let lcost := ∑ i∈S,p i*L i; let hcost := ∑ i∈S,p i*H i
  have avg : (∑ i∈S,p i*mix i)=(1-w)*lcost+w*hcost := by
    dsimp only [mix,lcost,hcost]; simp_rw [mul_add,mul_left_comm (p _),sum_add_distrib,←mul_sum]
  have above := sum_nonneg (s:=S) (fun i hi ↦ mul_nonneg (can.1 _ hi) (sub_nonneg.mpr (floor i).1))
  simp only [mul_sub,sum_sub_distrib,←sum_mul,can.2,one_mul] at above
  have maxes : lcost≤risk p ∧ hcost≤risk p := ⟨le_max_left ..,le_max_right ..⟩
  have gap (V : ℝ) (lo : lcost≤V) (hi : hcost≤V) : (1-w)*lcost+w*hcost≤V := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr ww.le) (sub_nonneg.mpr lo),
        mul_nonneg pw.le (sub_nonneg.mpr hi)]
  refine ⟨val.trans_le (le_trans (by linarith only [above,avg]) (gap _ maxes.1 maxes.2)),?_,?_⟩
  · intro best; have V : risk p=mix k := best.symm.trans val
    have equal : lcost=hcost := by
      by_contra ne; rcases lt_or_gt_of_ne ne with lt|lt <;> dsimp only [risk] at V
      · change max lcost hcost=mix k at V; rw [max_eq_right lt.le] at V
        nlinarith only [above,avg,V,mul_pos (sub_pos.mpr ww) (sub_pos.mpr lt)]
      · change max lcost hcost=mix k at V; rw [max_eq_left lt.le] at V
        nlinarith only [above,avg,V,mul_pos pw (sub_pos.mpr lt)]
    have av0 : (∑ i∈S,p i*mix i)=mix k := by
      rw [avg,←equal]
      change max lcost hcost=_ at V
      rw [←equal,max_self] at V
      nlinarith only [V]
    have none i (hi : i∈S) (a : i≠k) (b : i≠k+1) : p i=0 := by
      by_contra ne; have mlt := lt_of_le_of_ne (floor i).1 (fun e ↦ ((floor i).2 e).elim a b)
      have strict := single_le_sum (s:=S)
        (fun j hj ↦ mul_nonneg (can.1 j hj) (sub_nonneg.mpr (floor j).1)) hi
      simp only [mul_sub,sum_sub_distrib,←sum_mul,can.2,one_mul,av0,sub_self] at strict
      nlinarith only [strict,mul_pos (lt_of_le_of_ne (can.1 i hi) (Ne.symm ne)) (sub_pos.mpr mlt)]
    have reduce (f : ℕ → ℝ) : (∑ i∈S,p i*f i)=p k*f k+p (k+1)*f (k+1) := by
      have u := sum_subset (f:=fun i ↦ p i*f i)
        (show ({k,k+1}:Finset ℕ)⊆S by
          intro i h; rcases mem_insert.mp h with rfl|e
          · exact ks
          · exact mem_singleton.mp e ▸ js) (by
        intro i hi no
        have v := none i hi (fun e ↦ no (mem_insert.mpr (.inl e)))
          (fun e ↦ no (mem_insert.mpr (.inr (mem_singleton.mpr e))))
        simp [v])
      simpa [Nat.ne_of_lt (Nat.lt_succ_self k)] using u.symm
    have prob := reduce (fun _ ↦ 1); simp only [mul_one,can.2] at prob
    dsimp only [lcost,hcost] at equal; rw [reduce,reduce] at equal
    have coin : p (k+1)=t := by
      apply mul_right_cancel₀ den.ne'; dsimp only [diff] at *
      linear_combination -equal+(H k-L k)*prob-tk
    intro i hi; dsimp only [opt]; split_ifs with h j <;>
      first | subst i; linarith | exact none i hi h j
  · intro same; dsimp only [risk]; apply congrArg₂ max <;> apply sum_congr rfl <;>
      intro i hi <;> rw [same i hi]

end MathlibExt.Probability.LatentClauseInsertionRegret
