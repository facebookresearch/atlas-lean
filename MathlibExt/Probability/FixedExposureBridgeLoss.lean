/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Bridge prices under prescribed per-key exposures

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan considers static lookup tables. These randomized proposals must instead
allocate each prescribed amount across two independent lookups.
-/

@[expose] public section
namespace MathlibExt.Probability.FixedExposureBridgeLoss
open Finset

/-- **Priced double hits when two independent lookups split fixed key exposures.**
A key with prescribed exposure $w_i$ receives probabilities $p_i$ and
$w_i-p_i$ in the two proposals. Its duplicate probability is their product.
Each duplicate has loss $c_i$. When both proposals are normalized the total
exposure is two, not one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan considers static randomized lookup structures. These probes are independent
and charged for hitting the same named key rather than for a collision in a hash family. -/
noncomputable def loss {I : Type*} [Fintype I] (w c p : I → ℝ) := ∑ i,c i*p i*(w i-p i)

/-- **A single priced bridge suffices and every optimum specializes all other keys.**
On a finite nonempty roster take strictly positive exposures summing to two
and strictly positive duplicate losses. The two independent proposals each
sum to one and split the given exposure at each key. To compute the minimum
choose a set $S$ fully assigned to the first probe and a bridge $j$ outside
it. Keep choices whose residual $r=1-\sum_{i\in S}w_i$ is between zero and
$w_j$, inclusive. The smallest bill is the least $c_j r(w_j-r)$ among these
choices. Every minimizer splits at most one key strictly between the two
probes. Zero loss is possible exactly when some subset has exposure one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, p. 67. Vadhan motivates lookup algorithms for stored keys. Prescribed per-key exposure
and using two separate lookup laws lead to the priced bridge calculation here. -/
theorem bridges {I : Type*} [Fintype I] [Nonempty I] (w c : I → ℝ)
    (pos : ∀ i, 0 < w i ∧ 0 < c i) (two : ∑ i, w i = 2) :
    let legal := fun p : I → ℝ ↦ (∀ i,0≤p i ∧ p i≤w i) ∧ (∑ i,p i)=1
    let costs := {z : ℝ | ∃ S : Finset I,∃ j∉S,let r := 1-∑ i∈S,w i
      0≤r ∧ r≤w j ∧ z=c j*r*(w j-r)}
    ∃ K : ℝ,IsLeast {z | ∃ p,legal p ∧ loss w c p=z} K ∧ IsLeast costs K ∧
      (∀ p,legal p → loss w c p=K → ∀ i j,0<p i → p i<w i → 0<p j → p j<w j → i=j) ∧
      (K=0 ↔ ∃ S : Finset I,(∑ i∈S,w i)=1) := by
  classical
  intro legal costs
  let F := {p : I → ℝ | legal p}
  have compact : IsCompact F := by
    have sets : F=(Set.univ.pi fun i ↦ Set.Icc 0 (w i)) ∩ {p : I → ℝ | ∑ i,p i=1} := by
      ext x
      change ((∀ i, 0 ≤ x i ∧ x i ≤ w i) ∧ (∑ i,x i)=1) ↔
        (∀ i ∈ (Set.univ : Set I), x i ∈ Set.Icc 0 (w i)) ∧ (∑ i,x i)=1
      simp only [Set.mem_univ, forall_const, Set.mem_Icc]
    rw [sets]
    apply (isCompact_univ_pi (fun _ ↦ isCompact_Icc)).inter_right
    exact isClosed_eq (by fun_prop) continuous_const
  have live : F.Nonempty := by
    refine ⟨fun i ↦ w i/2,?_,?_⟩
    · intro i; exact ⟨div_nonneg (pos i).1.le (by norm_num),by linarith [(pos i).1]⟩
    · rw [←sum_div,two]; norm_num
  obtain ⟨p,hp,best⟩ := compact.exists_isMinOn live (f:=loss w c) (by unfold loss; fun_prop)
  have best' (x : I → ℝ) (hx : legal x) : loss w c p≤loss w c x := best hx
  have single (x : I → ℝ) (hx : legal x) (eq : loss w c x=loss w c p) (i j : I)
      (pi : 0<x i) (ui : x i<w i) (pj : 0<x j) (uj : x j<w j) : i=j := by
    by_contra ne; let t := min (min (x i) (w i-x i)) (min (x j) (w j-x j))
    have pt : 0<t := lt_min (lt_min pi (sub_pos.mpr ui)) (lt_min pj (sub_pos.mpr uj))
    have caps : t≤x i ∧ t≤w i-x i ∧ t≤x j ∧ t≤w j-x j := by
      dsimp [t]; exact ⟨(min_le_left _ _).trans (min_le_left _ _),
        (min_le_left _ _).trans (min_le_right _ _),(min_le_right _ _).trans (min_le_left _ _),
        (min_le_right _ _).trans (min_le_right _ _)⟩
    let d := fun k ↦ (if k=i then t else 0)-(if k=j then t else 0)
    have sumd : (∑ k,d k)=0 := by simp [d,sum_sub_distrib]
    have fits (b : ℝ) (sg : b=1 ∨ b= -1) : legal (fun k ↦ x k+b*d k) := by
      constructor
      · intro k; change 0≤x k+b*d k ∧ x k+b*d k≤w k
        rcases caps with ⟨ti,wi,tj,wj⟩
        by_cases ki : k=i
        · subst k; have di : d i=t := by simp [d,ne]
          rw [di]; rcases sg with rfl|rfl <;> constructor <;> linarith [hx.1 i]
        · by_cases kj : k=j
          · subst k; have dj : d j= -t := by simp [d,ki]
            rw [dj]; rcases sg with rfl|rfl <;> constructor <;> linarith [hx.1 j]
          · simpa [d,ki,kj] using hx.1 k
      · rw [sum_add_distrib,←mul_sum,sumd,hx.2]; ring
    have L := best' _ (fits 1 (Or.inl rfl)); have R := best' _ (fits (-1) (Or.inr rfl))
    have term := sum_congr (s₁:=(univ:Finset I)) rfl (fun k _ ↦ show
      c k*(x k+1*d k)*(w k-(x k+1*d k))+c k*(x k+ -1*d k)*(w k-(x k+ -1*d k))=
        c k*x k*(w k-x k)+c k*x k*(w k-x k)-2*(c k*(d k)^2) by ring)
    simp only [sum_sub_distrib,sum_add_distrib,←mul_sum] at term
    have big := single_le_sum (f:=fun k ↦ c k*(d k)^2)
      (fun k _ ↦ mul_nonneg (pos k).2.le (sq_nonneg _)) (mem_univ i)
    have di : d i=t := by simp [d,ne]
    rw [di] at big; unfold loss at L R eq
    linarith only [L,R,term,eq,big,mul_pos (pos i).2 (sq_pos_of_pos pt)]
  let split := fun (S : Finset I) (j : I) (r : ℝ) i ↦
    (if i∈S then w i else 0)+(if i=j then r else 0)
  have build (S : Finset I) (j : I) (out : j∉S) (r : ℝ) (pr : 0≤r ∧ r≤w j) (e : (∑ i∈S,w i)+r=1) :
      legal (split S j r) ∧ loss w c (split S j r)=c j*r*(w j-r) := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro i; by_cases h : i=j
      · subst i; simpa [split,out] using pr
      · by_cases hi : i∈S <;> simp [split,h,hi,(pos i).1.le]
    · simpa [split,sum_add_distrib] using e
    · unfold loss; rw [sum_eq_single j]
      · simp [split,out]
      · intro i _ ne; by_cases hi : i∈S <;> simp [split,hi,ne]
      · simp
  obtain ⟨j,spike⟩ : ∃ j,∀ i,i≠j → p i=0 ∨ p i=w i := by
    by_cases h : ∃ j,0<p j ∧ p j<w j
    · obtain ⟨j,l,u⟩ := h; refine ⟨j,fun i ne ↦ ?_⟩; by_contra! both
      exact ne (single p hp rfl i j (lt_of_le_of_ne (hp.1 i).1 (Ne.symm both.1))
        (lt_of_le_of_ne (hp.1 i).2 both.2) l u)
    · refine ⟨Classical.arbitrary I,fun i _ ↦ ?_⟩
      have b := hp.1 i; by_contra! ne
      exact h ⟨i,lt_of_le_of_ne b.1 (Ne.symm ne.1),lt_of_le_of_ne b.2 ne.2⟩
  let S := univ.filter fun i ↦ i≠j ∧ p i=w i
  have out : j∉S := by simp [S]
  have shape : p=split S j (p j) := by
    funext i; by_cases e : i=j
    · subst i; simp [split,out]
    · rcases spike i e with z|z
      · simp [split,S,e,z,(pos i).1.ne]
      · simp [split,S,e,z]
  have unit : (∑ i∈S,w i)+p j=1 := by
    have v := (congrArg (fun f : I → ℝ ↦ ∑ i,f i) shape).symm.trans hp.2
    simpa [split,sum_add_distrib] using v
  have cand := (build S j out (p j) (hp.1 j) unit).2
  have minmem : loss w c p∈costs := by
    refine ⟨S,j,out,?_⟩; dsimp only; rw [show 1-∑ i∈S,w i=p j by linarith only [unit]]
    exact ⟨(hp.1 j).1,(hp.1 j).2,congrArg (loss w c) shape |>.trans cand⟩
  have nn (x : I → ℝ) (ok : legal x) : 0≤loss w c x :=
    sum_nonneg fun i _ ↦ mul_nonneg (mul_nonneg (pos i).2.le (ok.1 i).1)
      (sub_nonneg.mpr (ok.1 i).2)
  refine ⟨loss w c p,⟨⟨p,hp,rfl⟩,fun _ ⟨x,ok,e⟩ ↦ e ▸ best' x ok⟩,⟨minmem,?_⟩,single,?_⟩
  · rintro z ⟨T,k,hk,lo,hi,rfl⟩; let r := 1-∑ i∈T,w i
    obtain ⟨ok,h⟩ := build T k hk r ⟨lo,hi⟩ (by dsimp [r]; ring)
    exact (best' _ ok).trans_eq h
  · constructor
    · intro zero; have z := cand.symm.trans ((congrArg (loss w c) shape).symm.trans zero)
      rcases mul_eq_zero.mp z with l|l
      · have m := (mul_eq_zero.mp l).resolve_left (pos j).2.ne'; exact ⟨S,by linarith only [m,unit]⟩
      · exact ⟨insert j S,by rw [sum_insert out]; linarith only [unit,l]⟩
    · rintro ⟨T,hT⟩; let x := fun i ↦ if i∈T then w i else 0
      have ok : legal x := ⟨fun i ↦ by by_cases h : i∈T <;> simp [x,h,(pos i).1.le],
        by simpa [x] using hT⟩
      have z : loss w c x=0 := sum_eq_zero fun i _ ↦ by by_cases h : i∈T <;> simp [x,h]
      exact le_antisymm ((best' x ok).trans_eq z) (nn p hp)

end MathlibExt.Probability.FixedExposureBridgeLoss
