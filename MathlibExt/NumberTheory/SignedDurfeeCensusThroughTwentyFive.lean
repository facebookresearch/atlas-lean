/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.List.GetD
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MurtySignedDurfee
public def legal : ℕ → List ℕ → Prop
  | _,[] => True
  | b,j::l => 0<j ∧ j≤b ∧ legal j l
public def parts : ℕ → ℕ → List (List ℕ)
  | 0,_ => [[]]
  | n+1,b => (List.range (min b (n+1))).flatMap fun i =>
      (parts (n-i) (i+1)).map (List.cons (i+1))
termination_by n _ => n
private lemma exactParts (n b : ℕ) : ∀ l,l∈parts n b ↔ l.sum=n ∧ legal b l := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases n with
    | zero =>
      intro l; cases l with
      | nil => simp [parts,legal]
      | cons a l => simp [parts,legal]; omega
    | succ n =>
      intro l; rw [parts,List.mem_flatMap]; constructor
      · rintro ⟨i,hi,h⟩; obtain ⟨v,hv,rfl⟩:=List.mem_map.mp h
        have q:=List.mem_range.mp hi; obtain ⟨es,el⟩:=(ih _ (by omega) _ _).mp hv
        exact ⟨by simp; omega,by exact ⟨by omega,by omega,el⟩⟩
      · rintro ⟨es,el⟩; cases l with
        | nil => simp at es
        | cons a l =>
          change 0<a ∧ a≤b ∧ legal a l at el; simp only [List.sum_cons] at es
          obtain ⟨i,rfl⟩:=Nat.exists_eq_succ_of_ne_zero (by omega : a≠0)
          exact ⟨i,List.mem_range.mpr (by omega),List.mem_map.mpr ⟨l,(ih _
            (by omega) _ _).mpr ⟨by omega,el.2.2⟩,rfl⟩⟩
private lemma uniqueParts (n b : ℕ) : (parts n b).Nodup := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    cases n with
    | zero => simp [parts]
    | succ n =>
      rw [parts,List.nodup_flatMap]; constructor
      · intro i _; exact (List.nodup_map_iff (List.cons_injective)).mpr (ih _ (by omega) _)
      · apply (List.nodup_range (n:=min b (n+1))).imp; intro a b he l h1 h2
        obtain ⟨x,_,rfl⟩:=List.mem_map.mp h1
        obtain ⟨y,_,q⟩:=List.mem_map.mp h2; exact he (by simpa using (List.cons.inj q).1.symm)
public def durfee (w : List ℕ) := (List.range w.length).countP (fun j => j<w.getD j 0)
public def conjugate (w : List ℕ) := (List.range (w.headD 0)).map (fun j => w.countP (fun a => j<a))
public def tally (n d : ℕ) (even : Bool) := (parts n n).countP
  (fun w => durfee w=d ∧ decide (w.length%2=0)=even)
public def fixed (n d : ℕ) := (parts n n).countP (fun w => durfee w=d ∧ w=conjugate w)
public def restricted (n d : ℕ) := if d^2≤n ∧ (n-d^2)%2=0 then (parts ((n-d^2)/2) d).length else 0
private lemma census (n : Fin 26) (d : Fin 6) : (-1:ℤ)^n.val*((tally n d true:ℤ)-tally n d
    false)=fixed n d ∧ fixed n d=restricted n d :=
  (by decide +kernel : ∀ (n:Fin 26) (d:Fin 6),(-1:ℤ)^n.val*((tally n d true:ℤ)-tally n d
    false)=fixed n d ∧ fixed n d=restricted n d) n d
private lemma limit (n : Fin 26) (w : List ℕ) (h : w ∈ parts n n) : durfee w<6 :=
  (by decide +kernel : ∀ n:Fin 26,∀ w∈parts n n, durfee w<6) n w h
public def totals : Fin 4 → Fin 6 → ℕ := ![![0,0,5,0,3,0],![0,1,0,8,0,0],![0,0,6,0,5,0],![0,1,
    0,10,0,1]]
open PowerSeries
private noncomputable def geom (j : ℕ) : PowerSeries ℤ := PowerSeries.mk (fun k => if j∣k
    then 1 else 0)
private lemma geometric (j : ℕ) (hj : 0 < j) : (1 - PowerSeries.X ^ j)*geom j = 1 := by
  ext n; rw [sub_mul,one_mul,map_sub,coeff_X_pow_mul',coeff_one]; simp only [geom,coeff_mk]
  by_cases hn:j≤n
  · have e : j∣n-j ↔ j∣n := by
      have v:=Nat.dvd_add_self_right (m:=j) (n:=n-j)
      simpa [Nat.sub_add_cancel hn,add_comm] using v.symm
    rw [ite_eq_left hn]
    have ne:n≠0 := by omega
    simp [e,ne]
  · rw [ite_eq_right hn]; by_cases e:n=0
    · subst n; simp
    · have v:¬j∣n := fun h => hn (Nat.le_of_dvd (by omega) h); simp [v,e]
public noncomputable def generating (d : ℕ) := ∏ i∈Finset.range d, geom (i+1)
private lemma inverseLaw (d : ℕ) : (∏ i∈Finset.range d,(1-(PowerSeries.X:PowerSeries
    ℤ)^(i+1)))*generating d=1 := by
  unfold generating; rw [←Finset.prod_mul_distrib]; simp_rw [geometric _ (Nat.succ_pos _)]; simp
private lemma restrictedCoeff (d n : ℕ) (hd : d ≤ 5) (hn : n ≤ 25) :
    coeff n (generating d) = ((parts n d).length : ℤ) := by
  induction d generalizing n with
  | zero =>
    simp only [generating,Finset.range_zero,Finset.prod_empty,coeff_one]
    exact (by decide +kernel : ∀ n:Fin 26, (if n.val=0 then (1:ℤ) else 0)=((parts n.val
      0).length:ℤ)) ⟨n,by omega⟩
  | succ d ih =>
    change coeff n (∏ i∈Finset.range (d+1),geom (i+1))=_
    rw [Finset.prod_range_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    change (∑ j∈Finset.range (n+1),coeff j (generating d)*coeff (n-j) (geom (d+1)))=_
    calc
      _ = ∑ j∈Finset.range (n+1),((parts j d).length:ℤ)*(if d+1∣n-j then 1 else 0) := by
        apply Finset.sum_congr rfl; intro j hj; have := Finset.mem_range.mp hj
        rw [ih _ (by omega) (by omega)]; simp [geom]
      _ = _ := (by decide +kernel : ∀ (d:Fin 5) (n:Fin 26),
        (∑ j∈Finset.range (n.val+1),((parts j d.val).length:ℤ)*(if d.val+1∣n.val - j then 1
          else 0)) = ((parts n.val (d.val+1)).length:ℤ)) ⟨d,by omega⟩ ⟨n,by omega⟩
private lemma readCoeff (n : Fin 26) (d : Fin 6) (hn : d.val ^ 2 ≤ n.val)
    (he : (n.val - d.val ^ 2) % 2 = 0) :
    coeff ((n.val - d.val ^ 2)/2) (generating d.val) = (fixed n.val d.val:ℤ) := by
  rw [(census n d).2]; unfold restricted; rw [ite_eq_left ⟨hn,he⟩]
  exact restrictedCoeff _ _ (by omega) (by have := n.isLt; omega)
end MurtySignedDurfee
open MurtySignedDurfee

/-- **A signed Durfee census through weight twenty-five.**
For each $0\le n\le25$, group partitions of $n$ by Durfee size $d$. Within each group,
$(-1)^n$ times the number of partitions of even length minus that of odd length, with
the difference taken before multiplication, equals the number fixed by conjugation.
It is the number of partitions of $(n-d^2)/2$ into parts at most $d$ if $n-d^2$ is
nonnegative and even, and zero otherwise. Equivalently it is that coefficient in
$\prod_{j=1}^d(1-q^j)^{-1}$. Only $d=0,1,2,3,4,5$ can occur. At
$n=22,23,24,25$ the fixed counts in this order are $(0,0,5,0,3,0),(0,1,0,8,0,0)$,
$(0,0,6,0,5,0),(0,1,0,10,0,1)$.

Source: M. Ram Murty, *Some Reflections on the Partition Function*, in *Some Contributions to
Number Theory and Beyond*, Fields Inst. Commun. 90, Springer, 2026,
[§6 (Durfee squares) and §8, Theorem 2, pp. 43–46](https://www.queensu.ca/academia/ram-murty/sites/acadmurtwww/files/uploaded_files/Papers/Partitions.pdf#page=11).
Theorem 2 there states the signed identity summed over all partitions of $n$. The refinement
by Durfee size, the count by partitions of $(n-d^2)/2$ into parts at most $d$ and the census
through weight twenty-five are derived here. -/
public theorem a_signed_durfee_census_through_weight_twenty_five :
    (∀ (n b:ℕ) (w:List ℕ),w∈parts n b ↔ w.sum=n ∧ legal b w) ∧ (∀ n b:ℕ,(parts n b).Nodup) ∧
    (∀ (n:Fin 26) (w:List ℕ),w.sum=n.val → legal n.val w → durfee w<6) ∧
    (∀ (n:Fin 26) (d:Fin 6),(-1:ℤ)^n.val*((tally n d true:ℤ)-tally n d false)=fixed n d ∧
      fixed n d=restricted n d) ∧ (∀ (j:Fin 4) (d:Fin 6),fixed (22+j.val) d.val=totals j d) ∧
    (∀ d:ℕ,(∏ i∈Finset.range d,(1-(PowerSeries.X:PowerSeries ℤ)^(i+1)))*generating d=1) ∧
    (∀ (n:Fin 26) (d:Fin 6),d.val^2≤n.val → (n.val-d.val^2)%2=0 →
      PowerSeries.coeff ((n.val-d.val^2)/2) (generating d.val)=(fixed n.val d.val:ℤ)) := by
  exact ⟨exactParts,uniqueParts,fun n w h l => limit n w ((exactParts _ _ w).mpr ⟨h,l⟩),
    census,by decide +kernel,inverseLaw,readCoeff⟩
end MetaMathlibExt
