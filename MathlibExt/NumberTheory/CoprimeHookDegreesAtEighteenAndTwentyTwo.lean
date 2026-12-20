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
public import MathlibExt.Combinatorics.YoungTableaux.HookLengthFormula
import Mathlib.Tactic

namespace MetaMathlibExt
namespace MurtyDegrees
/-- **Weakly decreasing positive lists bounded by `b`.** `legal b w` holds when every entry of
$w$ is positive, the first entry is at most $b$, and each later entry is at most the one before
it. -/
public def legal : ℕ → List ℕ → Prop
  | _,[] => True
  | b,j::l => 0<j ∧ j≤b ∧ legal j l
private instance legalDec (b : ℕ) (w : List ℕ) : Decidable (legal b w) :=
  match w with
  | [] => isTrue trivial
  | a::w => letI := legalDec a w; inferInstanceAs (Decidable (0<a ∧ a≤b ∧ legal a w))
/-- **Enumeration of partitions with bounded parts.** `parts n b` lists the weakly decreasing
lists of positive integers with sum $n$ and first entry at most $b$, built by choosing the first
entry $i+1\le\min(b,n)$ and following it with each list of `parts (n-i-1) (i+1)`. The main
theorem's first two conjuncts prove that it contains exactly these lists, once each. -/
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
/-- **Durfee size.** For row lengths $w=(w_0,w_1,\dots)$, the number of indices $j$, counted
from $0$, with $j<w_j$. For a weakly decreasing list this is the side of the Durfee square. -/
public def durfee (w : List ℕ) := (List.range w.length).countP (fun j => j<w.getD j 0)
/-- **Conjugate row lengths.** For $j$ below the first entry of $w$, entry $j$ (from $0$) is the
number of entries of $w$ greater than $j$: for a weakly decreasing list these are the column
lengths of its diagram. -/
public def conjugate (w : List ℕ) := (List.range (w.headD 0)).map (fun j => w.countP (fun a => j<a))
/-- **Hook product of a list of row lengths.** The product, over rows $i$ and positions
$j<w_i$ (both from $0$), of $w_i-j-1$ plus the number of later rows longer than $j$, plus one.
`hookProd_eq_prod_hookLength` identifies it with the product of hook lengths. -/
public def hookProd (w : List ℕ) := ((List.range w.length).map (fun i =>
  ((List.range (w.getD i 0)).map (fun j => w.getD i 0-j-1+(w.drop (i+1)).countP
    (fun a => j<a)+1)).prod)).prod
/-- **Hook quotient.** $n!$ divided by `hookProd w` in natural numbers, where $n$ is the sum of
$w$. `degree_eq_sytCount` identifies it with the number of standard Young tableaux. -/
public def degree (w : List ℕ) := w.sum.factorial/hookProd w
/-- **The two weights.** $22$ when `b` is true and $18$ otherwise. -/
public def weight (b : Bool) := if b then 22 else 18
/-- **The four category counts.** In the order of `category`, $736,138,104,24$ at weight $22$
and $305,48,26,6$ at weight $18$. -/
public def counts (b : Bool) : Fin 4 → ℕ := if b then ![736,138,104,24] else ![305,48,26,6]
/-- **The largest quotients coprime to six.** $871355485$ at weight $22$ and $595595$ at
weight $18$. -/
public def top (b : Bool) := if b then 871355485 else 595595
/-- **The extremal shapes.** $(9,3,3,2,2,1,1,1)$ at weight $22$ and $(9,3,1,1,1,1,1,1)$ at
weight $18$. -/
public def shape (b : Bool) : List ℕ := if b then [9,3,3,2,2,1,1,1] else [9,3,1,1,1,1,1,1]
/-- **Divisibility category of a number.** $0$ if $d$ is divisible by both $2$ and $3$, $1$ if
by $2$ only, $2$ if by $3$ only, and $3$ if by neither. -/
public def category (d : ℕ) := (if d%2=0 then 0 else 2)+(if d%3=0 then 0 else 1)
open MathlibExt.Combinatorics.YoungTableaux.HookLength
  MathlibExt.Combinatorics.YoungTableaux.HookLengthWanted

private lemma legal_spec : ∀ (b : ℕ) (w : List ℕ), legal b w →
    (∀ x ∈ w, 0 < x ∧ x ≤ b) ∧ w.SortedGE
  | _, [], _ => ⟨by simp, List.Pairwise.nil.sortedGE⟩
  | b, j :: l, ⟨hj, hjb, hl⟩ => by
    obtain ⟨h1, h2⟩ := legal_spec j l hl
    refine ⟨?_, List.sortedGE_cons.mpr ⟨fun x hx => (h1 x hx).2, h2⟩⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ⟨hj, hjb⟩
    · exact ⟨(h1 x hx).1, (h1 x hx).2.trans hjb⟩

private lemma countP_split (w : List ℕ) (hw : w.SortedGE) (j i : ℕ) (hi : i < w.length)
    (hj : j < w[i]) :
    w.countP (fun a => j < a) = i + 1 + (w.drop (i + 1)).countP (fun a => j < a) := by
  conv_lhs => rw [← List.take_append_drop (i + 1) w]
  rw [List.countP_append]
  congr 1
  rw [List.countP_eq_length.mpr]
  · simp only [List.length_take]; omega
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
    simp only [List.length_take] at hk
    have hk' : k ≤ i := by omega
    have : w[i] ≤ w[k] := hw.getElem_ge_getElem_of_le hk'
    simp only [List.getElem_take, decide_eq_true_eq]
    omega

private lemma colLen_ofRowLens (w : List ℕ) (hw : w.SortedGE) (j : ℕ) :
    (YoungDiagram.ofRowLens w hw).colLen j = w.countP (fun a => j < a) := by
  have key : ∀ i, i < (YoungDiagram.ofRowLens w hw).colLen j ↔
      i < w.countP (fun a => j < a) := by
    intro i
    rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_ofRowLens]
    dsimp only
    constructor
    · rintro ⟨hi, hj⟩
      rw [countP_split w hw j i hi hj]
      omega
    · intro h
      by_contra hn
      have : w.countP (fun a => j < a) ≤ i := by
        by_cases hi : i < w.length
        · have hle : w[i] ≤ j := by
            by_contra hlt
            exact hn ⟨hi, by omega⟩
          have hz : (w.drop i).countP (fun a => j < a) = 0 := by
            refine List.countP_eq_zero.mpr fun a ha => ?_
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ha
            simp only [List.length_drop] at hk
            have : w[i + k] ≤ w[i] := hw.getElem_ge_getElem_of_le (Nat.le_add_right i k)
            simp only [List.getElem_drop, decide_eq_true_eq]
            omega
          conv_lhs => rw [← List.take_append_drop i w]
          rw [List.countP_append, hz, Nat.add_zero]
          exact (List.countP_le_length).trans (by simp)
        · exact List.countP_le_length.trans (by omega)
      omega
  exact le_antisymm (not_lt.mp fun h => lt_irrefl _ ((key _).mp h))
    (not_lt.mp fun h => lt_irrefl _ ((key _).mpr h))

private lemma listProd (n : ℕ) (f : ℕ → ℕ) :
    ((List.range n).map f).prod = ∏ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.prod_append, ih,
      Finset.prod_range_succ]; simp

/-- **The list hook product is the hook-length product of the Young diagram.**
For a weakly decreasing list $w$ of row lengths, `hookProd w` equals the product of the hook
lengths over the cells of the Young diagram with these row lengths.

Source: R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
Chapter 8, before Theorem 8.1, defines the hook length (not read; unverified). The agreement
with the list form is proved here. -/
public theorem hookProd_eq_prod_hookLength (w : List ℕ) (hw : w.SortedGE) :
    hookProd w = ∏ c ∈ (YoungDiagram.ofRowLens w hw).cells,
      hookLength (YoungDiagram.ofRowLens w hw) c := by
  rw [Finset.prod_finset_product (YoungDiagram.ofRowLens w hw).cells (Finset.range w.length)
    (fun i => Finset.range (w.getD i 0))]
  · unfold hookProd
    rw [listProd]
    refine Finset.prod_congr rfl fun i hi => ?_
    rw [listProd]
    refine Finset.prod_congr rfl fun j hj => ?_
    simp only [Finset.mem_range] at hi hj
    rw [List.getD_eq_getElem _ _ hi] at hj ⊢
    unfold hookLength
    have hr := YoungDiagram.rowLen_ofRowLens (hw := hw) ⟨i, hi⟩
    simp only [Fin.getElem_fin] at hr ⊢
    rw [hr, colLen_ofRowLens, countP_split w hw j i hi hj]
    omega
  · intro p
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_ofRowLens, Finset.mem_range, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [List.getD_eq_getElem _ _ h1]⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rwa [List.getD_eq_getElem _ _ h1] at h2⟩

/-- **The hook quotient counts standard Young tableaux.**
For a weakly decreasing list $w$ of positive row lengths, `degree w` is the number of standard
Young tableaux of the Young diagram with these row lengths.

Source: R. P. Stanley, *Topics in Algebraic Combinatorics*, author's draft of 1 February 2013,
Theorem 8.1, the hook length formula (not read; unverified). This consequence for the list form
is proved here. -/
public theorem degree_eq_sytCount (w : List ℕ) (hw : w.SortedGE) (hpos : ∀ x ∈ w, 0 < x) :
    degree w = sytCount (YoungDiagram.ofRowLens w hw) := by
  have h := sytCount_mul_prod_hookLength (YoungDiagram.ofRowLens w hw)
  have pos : 0 < hookProd w := by
    rw [hookProd_eq_prod_hookLength w hw]
    exact Finset.prod_pos fun c hc => hookLength_pos hc
  rw [← hookProd_eq_prod_hookLength w hw, ← YoungDiagram.sum_rowLens_eq_card,
    YoungDiagram.rowLens_ofRowLens_eq_self hpos] at h
  unfold degree
  rw [← h, Nat.mul_div_cancel _ pos]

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
by positive Durfee size are $4,2$ and $2,12,10$ respectively. For every enumerated partition
the quotient $f$ equals the number of standard Young tableaux of its diagram. Murty recalls the hook
formula identifying the quotients with representation dimensions; the counts are derived here.

Source: M. Ram Murty, *Some Reflections on the Partition Function*, in B. Balasubramanyam et al.
(eds.), *Some Contributions to Number Theory and Beyond*, Fields Institute Communications 90,
Springer, 2026,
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
        (degree w=top b ↔ w=shape b ∨ w=conjugate (shape b)))) ∧
    (∀ (n b : ℕ) (w : List ℕ), w ∈ parts n b →
      ∃ hw : w.SortedGE, degree w =
        MathlibExt.Combinatorics.YoungTableaux.HookLength.sytCount
          (YoungDiagram.ofRowLens w hw)) := by
  refine ⟨exactParts,uniqueParts,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,?_,?_⟩
  · intro b w hw hl; exact every b w ((exactParts _ _ w).mpr ⟨hw,hl⟩)
  · intro n b w h
    obtain ⟨hpos, hs⟩ := legal_spec b w ((exactParts n b w).mp h).2
    exact ⟨hs, degree_eq_sytCount w hs fun x hx => (hpos x hx).1⟩
end MetaMathlibExt
