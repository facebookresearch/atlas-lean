/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.List.PairPenalty

/-!
# Separating unavoidable pair costs from the price of a direction

Each unordered pair costs at least the smaller of its two prices, regardless of where
other candidates are placed. This baseline is invariant under permutations. The rest
is a sum of nonnegative directional margins, and vanishes precisely when every listed
pair is oriented in a cheapest direction. A tie between directions imposes no constraint.
-/

@[expose] public section
namespace List.PairPenalty
variable {α : Type*}

/-- **The pairwise lower envelope.** The cheaper orientation for each pair is used
without requiring all of those choices to extend to a single order.

Source: unordered-pair lower bound for an oriented sum, proved here. -/
def floorCost (p : α → α → ℕ) := total (fun x y => min (p x y) (p y x))

/-- **The extra cost paid beyond the pairwise lower envelope.** Only an orientation
strictly more expensive than its reverse contributes a positive amount.

Source: directional margins in the ordered-pair objective. -/
def regret (p : α → α → ℕ) := total (fun x y => p x y - p y x)

private theorem same_total (s : α → α → ℕ) (sym : ∀ x y, s x y = s y x) {l r : List α}
    (h : l.Perm r) : total s l = total s r := by
  induction h with
  | nil => rfl
  | cons x h ih => simp only [total,ih,(h.map (s x)).sum_eq]
  | swap x y l => simp only [total,map_cons,sum_cons]; rw [sym x y]; omega
  | trans _ _ ih jh => exact ih.trans jh

/-- **Every permutation pays the same baseline.**

Source: symmetry of minimum and adjacent transpositions. -/
theorem floor_perm (p : α → α → ℕ) {l r : List α} (h : l.Perm r) :
    floorCost p l = floorCost p r := same_total _ (fun _ _ => min_comm ..) h

/-- **Cost decomposes exactly as the invariant baseline plus directional regret.**
In voting applications the regret is a sum of backward majority *margins*, not a count
of backward majority edges.

Source: pointwise `min a b + (a - b) = a` for natural directed penalties. -/
theorem split_cost (p : α → α → ℕ) (l : List α) : total p l = floorCost p l + regret p l := by
  let f := fun (b : Bool) (x y : α) => if b then min (p x y) (p y x) else p x y - p y x
  have e : p = fun i j => ([true,false].map (fun b => f b i j)).sum := by
    funext i j; simp [f]; omega
  calc total p l = total (fun i j => ([true,false].map (fun b => f b i j)).sum) l :=
         congrArg (fun g => total g l) e
       _ = _ := by rw [total_sum]; simp [f,floorCost,regret]

/-- **The pairwise baseline is attained iff all earlier/later pairs use cheapest
directions.** `total p l = floorCost p l` holds exactly when every entry `x` of `l` and
every later entry `y` satisfy `p x y ≤ p y x`. With tied directions either order of a pair
is allowed.

Source: equality criterion for the lower envelope, proved here. -/
theorem floor_eq_iff (p : α → α → ℕ) (l : List α) : total p l = floorCost p l ↔
    l.Pairwise (fun x y => p x y ≤ p y x) := by
  have headZero (x : α) (q : List α) : (q.map (fun y => p x y - p y x)).sum = 0 ↔
      ∀ a ∈ q, p x a ≤ p a x := by
    induction q with
    | nil => simp
    | cons a q ih => simp [ih,Nat.sub_eq_zero_iff_le]
  have zero (q : List α) : regret p q = 0 ↔ q.Pairwise (fun x y => p x y ≤ p y x) := by
    induction q with
    | nil => simp [regret,total]
    | cons x q ih =>
      change (q.map (fun y => p x y - p y x)).sum + regret p q = 0 ↔ _
      simp [ih,List.pairwise_cons,headZero]
  rw [split_cost,← zero]; omega

end List.PairPenalty
