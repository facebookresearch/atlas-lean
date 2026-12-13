/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Set Real

private theorem geom_center (r : ℝ) (pos : 0 < r) (small : r < 1) (n : ℕ) :
    let g := fun k : ℕ => ∑ j ∈ range (k+1),(r^2)^j
    (n+1:ℝ)*r^n≤g n ∧ (0<n → (n+1:ℝ)*r^n<g n) := by
  intro g; induction n using Nat.twoStepInduction with
  | zero => simp [g]
  | one =>
    have h := sq_pos_of_ne_zero (sub_ne_zero.mpr small.ne)
    have s : (1+1:ℝ)*r^1<g 1 := by
      dsimp only [g]; rw [sum_range_succ,sum_range_succ]
      simp only [range_zero,sum_empty,pow_zero,zero_add,pow_one]
      nlinarith only [h]
    simp only [Nat.cast_one]; exact ⟨s.le,fun _ => s⟩
  | more k ih _ =>
    have form : g (k+2)=1+r^2*g k+(r^(k+2))^2 := by
      dsimp only [g]; rw [sum_range_succ,geom_sum_succ (x:=r^2) (n:=k+1)]
      rw [←pow_mul,←pow_mul,Nat.mul_comm 2 (k+2)]; ring
    have h := sq_pos_of_ne_zero (sub_ne_zero.mpr (pow_lt_one₀ pos.le small (by omega : k+2≠0)).ne)
    have w := mul_le_mul_of_nonneg_left ih.1 (sq_nonneg r)
    have s : (k+2+1:ℝ)*r^(k+2)<g (k+2) := by
      rw [form]; rw [pow_add] at h ⊢; nlinarith only [h,w]
    push_cast; exact ⟨s.le,fun _ => s⟩

/-- **Longer permitted deferrals strictly raise the cutoff for keeping a fixed pickup interval.**
A slot independently receives a request with probability $1-q$, $0<q<1$. A pickup
is useful only when its interval contains exactly one request. Compare a fixed period
$m\ge3$ with finite lotteries on integer intervals between $m-1$ and $m+D$, $D\ge m$,
with nonnegative weights summing to one and mean $m$.
The fixed period is at least as productive as every such calendar precisely when
$(m+D)\sum_{j=1}^D q^j\ge (m-1)D$. If this fails, advancing one slot with odds
$D:1$ against deferring $D$ slots strictly improves the useful rate. The displayed
criterion has a unique cutoff inside $(0,1)$ for each permitted deferral, and that
cutoff strictly increases with the deferral. The comparison below uses the common
positive scaling $q/(1-q)$ of the one-request probability; equal means also give the
same ordering per unit of time. Only deferrals at least as long as the base period
are included.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Definition 8.1, p. 207, supplies independent finite arrival choices. The
sharp deferral criterion and its monotone miss-rate frontier are proved here. -/
theorem single_request_pickup_deferral (m : ℕ) (pm : 3 ≤ m) :
    let S := fun (d : ℕ) (q : ℝ) => ∑ j∈range d,q^(j+1)
    let V := fun (q : ℝ) (k : ℕ) => (k:ℝ)*q^k
    ∃ c : ℕ → ℝ, StrictMonoOn c (Set.Ici m) ∧ ∀ d≥m,c d∈Ioo (0:ℝ) 1 ∧
      ∀ q∈Ioo (0:ℝ) 1, ((m+d:ℝ)*S d q=(m-1:ℝ)*d ↔ q=c d) ∧
      ((∀ {I : Type} [Fintype I] (w : I → ℝ) (k : I → ℕ),
          (∀ i,0≤w i) → (∑ i,w i)=1 → (∀ i,m-1≤k i ∧ k i≤m+d) →
          (∑ i,w i*k i)=m → (∑ i,w i*V q (k i))≤V q m) ↔ c d≤q) ∧
      (q<c d → (d:ℝ)*V q (m-1)+V q (m+d)>(d+1:ℝ)*V q m) := by
  classical
  intro S V
  let G := fun (d : ℕ) (q : ℝ) => (m+d:ℝ)*S d q-(m-1:ℝ)*d
  have mp : (1:ℝ)<m := by exact_mod_cast (show 1<m by omega)
  have inc d (pd : 0<d) : StrictMonoOn (G d) (Set.Icc (0:ℝ) 1) := by
    intro x hx y _ xy; dsimp only [G]; apply sub_lt_sub_right
    apply mul_lt_mul_of_pos_left _ (by positivity)
    exact sum_lt_sum_of_nonempty ⟨0,mem_range.mpr pd⟩ fun j _ => pow_lt_pow_left₀ xy hx.1 (by omega)
  have root d (pd : 0<d) : ∃ x∈Ioo (0:ℝ) 1,G d x=0 := by
    have dd : (0:ℝ)<d := by exact_mod_cast pd
    have lo : G d 0<0 := by
      dsimp only [G,S]; simpa using mul_pos (sub_pos.mpr mp) dd
    have hi : 0<G d 1 := by dsimp only [G,S]; simp; nlinarith only [dd,sq_nonneg (d:ℝ)]
    have cc : Continuous (G d) := by dsimp only [G,S]; fun_prop
    obtain ⟨x,h,e⟩ := intermediate_value_Icc zero_le_one cc.continuousOn ⟨lo.le,hi.le⟩
    exact ⟨x,⟨lt_of_le_of_ne h.1 (by rintro rfl; linarith),
      lt_of_le_of_ne h.2 (by rintro rfl; linarith)⟩,e⟩
  let c := fun d : ℕ => if p : 0<d then (root d p).choose else 0
  have spec d (p : 0<d) : c d∈Ioo (0:ℝ) 1 ∧ G d (c d)=0 := by
    simpa only [c,dite_eq_left p] using (root d p).choose_spec
  have hsum (d : ℕ) (p : 0<d) q (hq : q∈Ioo (0:ℝ) 1) :
      (d:ℝ)*(d+2)*q^(d+1)<S d q*(1+S d q+q^(d+1)) := by
    let r := √q; have rpos : 0<r := sqrt_pos.mpr hq.1
    have rsq : r^2=q := sq_sqrt hq.1.le; have rsmall : r<1 := by nlinarith only [rsq,hq.2,rpos]
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
    have le := (geom_center r rpos rsmall n).1
    have lt := (geom_center r rpos rsmall (n+2)).2 (by omega)
    rw [rsq] at le lt
    have first : S (n+1) q=q*(∑ j∈range (n+1),q^j) := by
      dsimp only [S]; rw [mul_sum]; apply sum_congr rfl; intros; rw [pow_succ,mul_comm]
    have second : 1+S (n+1) q+q^(n+1+1)=∑ j∈range (n+2+1),q^j := by
      rw [sum_range_succ,geom_sum_succ (n:=n+1),first]; ring
    rw [second,first]; push_cast
    have w := mul_lt_mul_of_pos_left lt
      (mul_pos hq.1 (mul_pos (by positivity : (0:ℝ)<n+1) (pow_pos rpos n)))
    have vv := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left le hq.1.le)
      (sum_nonneg (s:=range (n+2+1)) fun i _ => (pow_pos hq.1 i).le)
    have cross : q*r^n*r^(n+2)=q^(n+2) := by rw [←rsq,←pow_add]; ring_nf
    push_cast at w
    calc ((n:ℝ)+1)*(n+1+2)*q^(n.succ+1) =
            q*(((n:ℝ)+1)*r^n)*((n+2+1)*r^(n+2)) := by rw [←cross]; ring
         _ < _ := w.trans_le vv
  have next d (p : 0<d) : c d<c (d+1) := by
    let q := c d; have ⟨hq,e⟩ := spec d p; have ⟨hy,E⟩ := spec (d+1) (by omega)
    have gap := hsum d p q hq; have small : S d q<(d:ℝ) := by
      calc S d q < ∑ _j∈range d,(1:ℝ) := sum_lt_sum_of_nonempty ⟨0,mem_range.mpr p⟩
                  fun j _ => pow_lt_one₀ hq.1.le hq.2 (by omega)
           _ = _ := by simp
    have n : G (d+1) q<0 := by
      have step : S (d+1) q=S d q+q^(d+1) := sum_range_succ _ _
      change (m+d:ℝ)*S d q-(m-1:ℝ)*d=0 at e
      have iden : G (d+1) q*((d:ℝ)-S d q)=
          (d:ℝ)*(d+2)*q^(d+1)-S d q*(1+S d q+q^(d+1)) := by
        dsimp only [G]; rw [step,Nat.cast_add_one]
        linear_combination ((d:ℝ)-S d q+1-q^(d+1))*e
      by_contra! non; linarith only [iden,gap,mul_nonneg non (sub_nonneg.mpr small.le)]
    apply ((inc (d+1) (by omega)).lt_iff_lt ⟨hq.1.le,hq.2.le⟩ ⟨hy.1.le,hy.2.le⟩).mp
    rw [E]; exact n
  have grow {i j : ℕ} (pi : 0 < i) (ij : i < j) : c i<c j := by
    induction j,ij using Nat.le_induction with
    | base => exact next i pi
    | succ k hk ih => exact ih.trans (next k (by omega))
  have cmp q (k : ℕ) :
      ((k+1:ℝ)*V q m-((k:ℝ)*V q (m-1)+V q (m+k)))=q^(m-1)*(1-q)*G k q := by
    have ge := geom_sum_mul q k
    have rel : S k q=q*(∑ i∈range k,q^i) := by
      dsimp only [S]; rw [mul_sum]; simp [pow_succ,mul_comm]
    dsimp only [V,G]; rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one,Nat.cast_add,pow_add,rel]
    have eq : q^m=q^(m-1)*q := by rw [←pow_succ]; congr 1; omega
    rw [eq]; linear_combination ((m+k:ℝ)*q^(m-1)*q)*ge
  refine ⟨c,fun i hi j _ ij => grow (by have : m ≤ i := hi; omega) ij,?_⟩
  intro d pd; have pos : 0<d := by omega
  obtain ⟨box,e⟩ := spec d pos
  refine ⟨box,?_⟩; intro q hq; have span : q∈Set.Icc (0:ℝ) 1 := ⟨hq.1.le,hq.2.le⟩
  have cut : ∀ k,0<k → (0≤G k q ↔ c k≤q) := by
    intro k pk; have ⟨B,E⟩ := spec k pk; rw [←E]; exact (inc k pk).le_iff_le ⟨B.1.le,B.2.le⟩ span
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  · rw [←sub_eq_zero,←e]; exact (inc d pos).injOn.eq_iff span ⟨box.1.le,box.2.le⟩
  · intro best; by_contra! no
    have neg := lt_of_not_ge fun x => (not_le_of_gt no) ((cut d pos).mp x)
    have loss := mul_neg_of_pos_of_neg (mul_pos (pow_pos hq.1 (m-1)) (sub_pos.mpr hq.2)) neg
    let w := fun i : Bool => (if i then 1 else (d:ℝ))/(d+1)
    let k := fun i : Bool => if i then m+d else m-1
    have dd : 0<(d:ℝ)+1 := by positivity
    have cm : ((m-1:ℕ):ℝ)=m-1 := by rw [Nat.cast_sub (by omega)]; simp
    have S0 : ∑ i,w i=1 := by simp [w]; field_simp; ring
    have M : (∑ i,w i*k i)=m := by simp [w,k,cm]; field_simp; ring
    have z := best w k (fun i => by cases i <;> dsimp [w] <;> positivity) S0
      (fun i => by cases i <;> dsimp [k] <;> omega) M
    simp [w,k] at z; field_simp [dd.ne'] at z
    nlinarith only [z,cmp q d,loss]
  · intro pivot I _ w k nn mass bound mean
    let v := V q m-V q (m-1)
    have line i : V q (k i)≤V q m+v*((k i:ℝ)-m) := by
      rcases lt_trichotomy (k i) m with lt|eq|gt
      · have r : k i=m-1 := by have h := (bound i).1; omega
        rw [r,Nat.cast_sub (by omega : 1≤m),Nat.cast_one]; dsimp only [v]; apply le_of_eq; ring
      · rw [eq]; simp
      · let j := k i-m; have jp : 0<j := by dsimp [j]; omega
        have jle : j≤d := by have z := (bound i).2; dsimp [j]; omega
        have cc : c j≤c d :=
          (lt_or_eq_of_le jle).elim (fun l => (grow jp l).le) (fun e => e ▸ le_rfl)
        have good := (cut j jp).mpr (cc.trans pivot)
        have slack := mul_nonneg
          (mul_nonneg (pow_nonneg hq.1.le (m-1)) (sub_nonneg.mpr hq.2.le)) good
        have z := cmp q j; have add : m+j=k i := by dsimp only [j]; omega
        have cast : (k i:ℝ)=(m:ℝ)+j := by exact_mod_cast add.symm
        rw [add] at z; rw [cast]; dsimp only [v]; linarith only [slack,z]
    have all := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (line i) (nn i)
    have l i : w i*(V q m+v*((k i:ℝ)-m))=w i*V q m+v*(w i*k i)-w i*(v*m) := by ring
    simp_rw [l] at all
    rw [sum_sub_distrib,sum_add_distrib,←sum_mul,←mul_sum,←sum_mul,mass,mean] at all
    linarith only [all]
  · intro low; have neg := lt_of_not_ge fun x => (not_le_of_gt low) ((cut d pos).mp x)
    have z := cmp q d; linarith only [z,mul_neg_of_pos_of_neg
      (mul_pos (pow_pos hq.1 (m-1)) (sub_pos.mpr hq.2)) neg]

end MathlibExt.Probability
