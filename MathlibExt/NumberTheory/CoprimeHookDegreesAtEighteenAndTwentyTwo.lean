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
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MurtyDegrees
public def legal : ℕ → List ℕ → Prop
  | _,[] => True
  | b,j::l => 0<j ∧ j≤b ∧ legal j l
private instance legalDec (b : ℕ) (w : List ℕ) : Decidable (legal b w) :=
  match w with
  | [] => isTrue trivial
  | a::w => letI := legalDec a w; inferInstanceAs (Decidable (0<a ∧ a≤b ∧ legal a w))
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
public def hookProd (w : List ℕ) := ((List.range w.length).map (fun i =>
  ((List.range (w.getD i 0)).map (fun j => w.getD i 0-j-1+(w.drop (i+1)).countP
    (fun a => j<a)+1)).prod)).prod
public def degree (w : List ℕ) := w.sum.factorial/hookProd w
public def weight (b : Bool) := if b then 22 else 18
public def counts (b : Bool) : Fin 4 → ℕ := if b then ![736,138,104,24] else ![305,48,26,6]
public def top (b : Bool) := if b then 871355485 else 595595
public def shape (b : Bool) : List ℕ := if b then [9,3,3,2,2,1,1,1] else [9,3,1,1,1,1,1,1]
public def category (d : ℕ) := (if d%2=0 then 0 else 2)+(if d%3=0 then 0 else 1)
private def casesAt (b : Bool) := parts (weight b) (weight b)
private lemma every (b : Bool) : ∀ w∈casesAt b, 0<hookProd w ∧ degree w*hookProd w=(weight
    b).factorial ∧
    (category (degree w)=3 → degree w≤top b ∧ (degree w=top b ↔ w=shape b ∨ w=conjugate
      (shape b))) :=
  (by decide +kernel : ∀ (b:Bool),∀ w∈casesAt b, 0<hookProd w ∧ degree w*hookProd w=(weight
    b).factorial ∧
    (category (degree w)=3 → degree w≤top b ∧ (degree w=top b ↔ w=shape b ∨ w=conjugate
      (shape b)))) b
end MurtyDegrees
open MurtyDegrees

/-- **Hook quotients coprime to six in weights eighteen and twenty-two.**
For each partition $\lambda$ of $n=18$ or $22$, let $f$ be $n!$ divided by its hook
product. In the order divisible by both 2 and 3, by 2 only, by 3 only, and by neither,
the counts are $305,48,26,6$ at 18 and $736,138,104,24$ at 22. At 18 the largest
quotient coprime to six is 595595, attained by $(9,3,1^6)$ and its conjugate. At 22
it is 871355485, attained by $(9,3,3,2,2,1^3)$ and its conjugate. The coprime counts
by positive Durfee size are $4,2$ and $2,12,10$ respectively. Murty recalls the hook
formula identifying the quotients with representation dimensions; the counts are derived here.

Source: M. Ram Murty, *Some Reflections on the Partition Function*,
[§6, pp. 42–43](https://www.queensu.ca/academia/ram-murty/sites/acadmurtwww/files/uploaded_files/Papers/Partitions.pdf#page=11). -/
public theorem hook_quotients_coprime_to_six_in_weights_eighteen_and_twenty_two :
    (∀ (n b:ℕ) (w:List ℕ), w∈parts n b ↔ w.sum=n ∧ legal b w) ∧
    (∀ n b:ℕ,(parts n b).Nodup) ∧
    (∀ b:Bool, (parts (weight b) (weight b)).length=(if b then 1002 else 385)) ∧
    (∀ (b:Bool) (i:Fin 4), (parts (weight b) (weight b)).countP
      (fun w => category (degree w)=i.val)=counts b i) ∧
    (∀ (b:Bool) (j:Fin 4), (parts (weight b) (weight b)).countP
      (fun w => category (degree w)=3 ∧ durfee w=j.val)=(if b then (![0,2,12,10]:Fin 4 →
        ℕ) else ![0,4,2,0]) j) ∧
    (∀ (b:Bool), degree (shape b)=top b ∧ degree (conjugate (shape b))=top b ∧ category (top b)=3 ∧
      (shape b).sum=weight b ∧ legal (weight b) (shape b) ∧ (conjugate (shape b)).sum=weight
        b ∧ legal (weight b) (conjugate (shape b))) ∧
    (∀ (b:Bool) (w:List ℕ), w.sum=weight b → legal (weight b) w → 0<hookProd w ∧
      degree w*hookProd w=(weight b).factorial ∧ (category (degree w)=3 → degree w≤top b ∧
        (degree w=top b ↔ w=shape b ∨ w=conjugate (shape b)))) := by
  refine ⟨exactParts,uniqueParts,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,?_⟩
  intro b w hw hl; exact every b w ((exactParts _ _ w).mpr ⟨hw,hl⟩)
end MetaMathlibExt
