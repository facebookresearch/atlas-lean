/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic

/-!
# Counting a first repeat with its entry position

First choose the ordered distinct orbit prefix after the seed. On that prefix the next
values of the map are forced, including the last value returning to the marked position.
Outside the prefix every image is free. No group structure on the state space is used.
-/

namespace MetaMathlibExt
open Function Set
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]
private abbrev Paths (v : V) (m : ℕ) := {b : Fin (m + 1) ↪ V // b 0 = v}
private def tails (v : V) (m : ℕ) : Paths v m ≃ (Fin m ↪ {x : V // x ≠ v}) where
  toFun b := ⟨fun i ↦ ⟨b.1 i.succ,fun e ↦ Fin.succ_ne_zero i (b.1.injective (e.trans b.2.symm))⟩,
    fun i j e ↦ Fin.succ_injective _ (b.1.injective (congrArg Subtype.val e))⟩
  invFun a := ⟨⟨Fin.cons v (fun i ↦ (a i).1),by
    intro i j; refine Fin.cases ?_ (fun i ↦ ?_) i <;> refine Fin.cases ?_ (fun j ↦ ?_) j
    · simp
    · simp [Ne.symm (a _).2]
    · simp [(a _).2]
    · simp only [Fin.cons_succ,Fin.succ_inj]; exact fun h ↦ a.injective (Subtype.ext h)⟩,rfl⟩
  left_inv b := by
    apply Subtype.ext; ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · exact b.2.symm
    · rfl
  right_inv a := by ext; rfl
private abbrev Good (v : V) (m : ℕ) (j : Fin (m + 1)) (f : V → V) :=
  Injective (fun i : Fin (m + 1) ↦ f^[i.val] v) ∧ f^[m + 1] v = f^[j.val] v
private def nextI {m : ℕ} (j i : Fin (m + 1)) : Fin (m + 1) :=
  if h : i.val<m then ⟨i.val+1,by omega⟩ else j
private def makeMap {v : V} {m : ℕ} (j : Fin (m + 1)) (b : Paths v m)
    (u : {x : V // x ∉ range b.1} → V) (x : V) : V := by
  classical
  exact if h : x∈range b.1 then b.1 (nextI j h.choose) else u ⟨x,h⟩
omit [Fintype V] in
private lemma onPath {v : V} {m : ℕ} (j : Fin (m + 1)) (b : Paths v m) (u) (i : Fin (m + 1)) :
    makeMap j b u (b.1 i) = b.1 (nextI j i) := by
  classical
  have h : b.1 i∈range b.1 := ⟨i,rfl⟩
  rw [makeMap,dite_eq_left h,b.1.injective h.choose_spec]
omit [Fintype V] in
private lemma iteratePath {v : V} {m : ℕ} (j : Fin (m + 1)) (b : Paths v m) (u) (i : Fin (m + 1)) :
    (makeMap j b u)^[i.val] v = b.1 i := by
  induction i using Fin.induction with
  | zero => exact b.2.symm
  | succ i ih =>
    rw [Fin.val_succ,Function.iterate_succ_apply']
    rw [show (makeMap j b u)^[i.val] v=b.1 i.castSucc from ih,onPath]
    simp only [nextI,Fin.val_castSucc,dite_eq_left i.isLt]; rfl
private def freeEquiv (v : V) (m : ℕ) (j : Fin (m + 1)) :
    (Σ b : Paths v m, {x : V // x ∉ range b.1} → V) ≃ {f : V → V // Good v m j f} := by
  classical
  let toF (x : Σ b : Paths v m, {y : V // y ∉ range b.1} → V) : {f : V → V // Good v m j f} :=
    ⟨makeMap j x.1 x.2,by
      have E := iteratePath j x.1 x.2
      refine ⟨fun i k h ↦ x.1.1.injective ((E i).symm.trans (h.trans (E k))),?_⟩
      rw [Function.iterate_succ_apply',show (makeMap j x.1 x.2)^[m] v=x.1.1 (Fin.last m) from
        E (Fin.last m),onPath,E j]; simp [nextI]⟩
  apply Equiv.ofBijective toF; constructor
  · rintro ⟨a,u⟩ ⟨b,w⟩ eq
    have e : makeMap j a u=makeMap j b w := congrArg Subtype.val eq
    have ab : a=b := by apply Subtype.ext; ext i; rw [←iteratePath j a u,←iteratePath j b w,e]
    subst b; suffices U : u=w by subst w; rfl
    ext x; have ex := congrFun e x.1; simpa only [makeMap,dite_eq_right x.2] using ex
  · rintro ⟨f,hf⟩
    let b : Paths v m := ⟨⟨fun i ↦ f^[i.val] v,hf.1⟩,rfl⟩
    let u (x : {y : V // y ∉ range b.1}) := f x.val
    refine ⟨⟨b,u⟩,Subtype.ext (funext fun x ↦ ?_)⟩
    change makeMap j b u x=f x
    by_cases h : x∈range b.1
    · obtain ⟨i,rfl⟩ := h; rw [onPath]; dsimp [nextI,b]; split_ifs with h
      · exact Function.iterate_succ_apply' ..
      · have eq : i.val=m := by omega
        rw [eq,←Function.iterate_succ_apply' f m v]; exact hf.2.symm
    · simp [makeMap,h,u]

omit [DecidableEq V] in
/-- **The exact first-repeat count is independent of the position revisited.**
Let $V$ be a finite set of size $N$, $v\in V$ and $m<N$. For each $0\le j\le m$, the number of maps
$f:V\to V$ with $v,f(v),\dots,f^m(v)$ distinct and $f^{m+1}(v)=f^j(v)$ is
$(N-1)(N-2)\cdots(N-m)\,N^{N-m-1}$, independent of $j$. Averaging over $j$ gives mean preperiod
$m/2$ and mean cycle length $(m+2)/2$.

Source: Andrew V. Sutherland, MIT 18.783 *Elliptic Curves*, Spring 2019, Lecture 10,
proof of Theorem 10.1, pp. 5–6, and Remark 10.2, p. 7,
<https://math.mit.edu/classes/18.783/2019/LectureNotes10.pdf#page=5>.
The joint count and exact finite means are derived here from the distinct-prefix argument. -/
public theorem uniform_endofunction_first_repeat_and_entry_joint_count
    (v : V) (m : ℕ) (_hm : m < Fintype.card V) :
    (∀ j : Fin (m + 1), Nat.card {f : V → V //
      Injective (fun i : Fin (m + 1) ↦ f^[i.val] v) ∧ f^[m + 1] v = f^[j.val] v} =
      (Fintype.card V - 1).descFactorial m * (Fintype.card V) ^ (Fintype.card V - (m + 1))) ∧
    ((∑ j : Fin (m + 1), (j.val : ℚ)) / (m + 1) = m/2) ∧
    ((∑ j : Fin (m + 1), ((m + 1 : ℚ) - j.val)) / (m + 1) = (m + 2)/2) := by
  classical
  constructor
  · intro j; rw [←Nat.card_congr (freeEquiv v m j),Nat.card_eq_fintype_card,Fintype.card_sigma]
    have size (b : Paths v m) : Fintype.card {x : V // x∉range b.1}=Fintype.card V-(m + 1) := by
      rw [Fintype.card_subtype_compl]; congr 1
      exact (Fintype.card_congr (Equiv.ofInjective b.1 b.1.injective)).symm.trans
        (Fintype.card_fin _)
    have P := Fintype.card_congr (tails v m)
    simp only [Fintype.card_embedding_eq,Fintype.card_fin,Fintype.card_subtype_compl,
      Fintype.card_subtype_eq] at P
    change (∑ b : Paths v m, Fintype.card ({x : V // x ∉ range b.1} → V)) = _
    simp only [Fintype.card_fun,size,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    rw [P]; rfl
  · have hsum : (∑ j : Fin (m + 1), (j.val:ℚ))=m*(m + 1)/2 := by
      have H := Finset.sum_range_id_mul_two (m + 1)
      rw [Nat.add_sub_cancel] at H
      have eq : (∑ i ∈ Finset.range (m + 1), (i:ℚ))*2 = ((m + 1:ℕ):ℚ)*m := by
        rw [←Nat.cast_sum]; exact_mod_cast H
      rw [Fin.sum_univ_eq_sum_range]
      simpa only [eq_div_iff (by norm_num : (2:ℚ)≠0),Nat.cast_add,Nat.cast_one,
        mul_comm (m:ℚ)] using eq
    have H : (m:ℚ)+1≠0 := by positivity
    constructor
    · rw [hsum]; field_simp
    · rw [Finset.sum_sub_distrib,hsum]
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_add,Nat.cast_one]
      field_simp; ring

end
end MetaMathlibExt
