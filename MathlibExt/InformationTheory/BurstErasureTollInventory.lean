/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Count
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-!
# Gap inventory from optimal burst erasure prices

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruptions, pp. 132–134. Vadhan measures the fraction of coordinates where
words disagree. This charged burst-erasure model and the gap inverse are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.BurstErasureTollInventory

/-- **Minimum erasure bill evaluated from the internal agreement gaps.** Start with
one required disagreement, and after each gap erase one further required site. The
first burst pays its start toll. A gap may be filled completely, or a fresh burst can
start after it. Padding before the first or after the last required site is unnecessary.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruptions, pp. 132–134. Vadhan measures the fraction of coordinates
where words disagree. The length-plus-start-toll cost of hiding their positions is defined here.
-/
def optimum (t : ℕ) (g : List ℕ) := 1+t+g.length+(g.map (min t)).sum

/-- **Charge for an erasure script inside one agreement gap.** A true entry erases
one position. The preceding erasure status is supplied, and the required disagreement
at the right end starts a new burst if the last gap position was retained. Its unit
length charge is accounted for separately.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruptions, pp. 132–134. Vadhan studies corruption of finite words. This
gap-local script cost is defined here. -/
def block (t : ℕ) : Bool → List Bool → ℕ
  | prev,[] => if prev then 0 else t
  | prev,b::L => (if b then 1+(if prev then 0 else t) else 0)+block t b L

/-- **Total charged bill for hiding consecutive disagreements.** The script is a list
of agreement gaps, with each gap storing its individual erasure choices. There is one
more mandatory erased site than gaps and the first one opens a burst.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruptions, pp. 132–134. Vadhan measures coordinate disagreement. This
burst-script bill is defined here. -/
def whole (t : ℕ) (script : List (List Bool)) :=
  1+t+script.length+(script.map (block t true)).sum

private theorem bounds (t : ℕ) (w : List Bool) :
    (w.all id=true → block t true w=w.length) ∧ (w.all id=false → t≤block t true w) ∧
      t≤block t false w := by
  induction w with
  | nil => simp [block]
  | cons b w ih =>
    obtain ⟨yes,no,lo⟩ := ih
    cases b <;> cases e : w.all id <;> simp [block,e,List.all_cons] at * <;> omega

/-- **The optimal toll curve determines the entire positive gap inventory.**
A script selects individual agreement positions to erase inside each gap between
successive disagreements; both bounding disagreements must be erased. Erasing one
symbol costs one and a run start costs a nonnegative integer toll. The stated cost is
least over all such scripts, including those erasing a disconnected subset of a gap.
When the toll increases by one, the optimum increases by one plus the number of gaps
strictly longer than the old toll. Thus two cost curves agree exactly when the number
of gaps at each positive threshold and the total number of gaps agree.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1, finite words and corruptions, pp. 132–134. Vadhan studies errors on finite words. Optimal
burst erasure with a start charge and recovery of its gap inventory are proved here. -/
theorem inventory (g : List ℕ) :
    (∀ t,IsLeast {c : ℕ | ∃ w : List (List Bool),w.map List.length=g ∧ whole t w=c} (optimum t g)) ∧
    (∀ t,optimum (t+1) g=optimum t g+1+g.countP (fun k ↦ decide (t<k))) ∧
      ∀ h : List ℕ,(∀ t,optimum t g=optimum t h) ↔ g.length=h.length ∧
        ∀ t,g.countP (fun k ↦ decide (t<k))=h.countP (fun k ↦ decide (t<k)) := by
  have choice (t k : ℕ) : ∃ w : List Bool,w.length=k ∧ block t true w=min t k := by
    by_cases h : k≤t
    · refine ⟨List.replicate k true,by simp,?_⟩; rw [min_eq_right h]
      induction k with
      | zero => rfl
      | succ k ih => simp [List.replicate_succ,block,ih (by omega),Nat.add_comm]
    · refine ⟨List.replicate k false,by simp,?_⟩; rw [min_eq_left (by omega)]
      cases k with
      | zero => omega
      | succ k =>
        have z : block t false (List.replicate k false)=t := by
          clear h; induction k with | zero => rfl | succ k ih => simp [List.replicate_succ,block,ih]
        simp [List.replicate_succ,block,z]
  have inc (t : ℕ) (G : List ℕ) :
      optimum (t+1) G=optimum t G+1+G.countP (fun k ↦ decide (t<k)) := by
    induction G with
    | nil => simp [optimum,Nat.add_assoc]
    | cons k G ih =>
      dsimp [optimum] at *; simp only [List.map_cons,List.sum_cons,List.countP_cons]
      by_cases h : t<k <;> simp [h] <;> omega
  have zero (L : List ℕ) : (L.map (min 0)).sum=0 := by
    induction L with | nil => rfl | cons a L ih => simp [ih]
  refine ⟨?_,fun t ↦ inc t g,?_⟩
  · intro t; have existsScript (G : List ℕ) : ∃ w : List (List Bool),w.map List.length=G ∧
        (w.map (block t true)).sum=(G.map (min t)).sum := by
      induction G with
      | nil => exact ⟨[],rfl,rfl⟩
      | cons k G ih =>
        obtain ⟨b,l,e⟩ := choice t k; obtain ⟨w,sz,eq⟩ := ih
        exact ⟨b::w,by simp [l,sz],by simp [e,eq]⟩
    obtain ⟨w,sz,eq⟩ := existsScript g
    have len : w.length=g.length := by rw [← sz,List.length_map]
    refine ⟨⟨w,sz,by simp only [whole,optimum,len,eq]⟩,?_⟩
    rintro c ⟨W,rfl,rfl⟩; dsimp only [optimum,whole]
    simp only [List.length_map]; apply Nat.add_le_add_left
    clear sz eq len w
    induction W with
    | nil => rfl
    | cons b W ih =>
      have h := bounds t b; have le : min t b.length≤block t true b := by
        cases e : b.all id; · exact (min_le_left ..).trans (h.2.1 e)
        exact (min_le_right ..).trans_eq (h.1 e).symm
      exact Nat.add_le_add le ih
  · intro h; constructor
    · intro eq; have sz (L : List ℕ) : optimum 0 L=1+L.length := by simp [optimum,zero]
      have e := eq 0; rw [sz,sz] at e; refine ⟨by omega,?_⟩; intro t
      have a := inc t g; have b := inc t h; rw [eq,eq] at a; omega
    · rintro ⟨sz,eq⟩ t; induction t with
      | zero => simp [optimum,sz,zero]
      | succ t ih => rw [inc,inc,ih,eq]

end MathlibExt.InformationTheory.BurstErasureTollInventory
