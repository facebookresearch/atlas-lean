/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic

/-! # Ordering independent offers for a unit-demand buyer -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.PurchaseOrderPremium

/-- **Continuation cost with one optional purchase.** Starting at the front of a finite
list, a buyer seeks one item. Offer $i$ is independently available with probability $p_i$ at
price $c_i$. On availability the buyer may pay that price and finish, or pass irrevocably.
If no purchase is made a fallback costs $x$. Future availability is unknown when deciding.
The continuation value is the minimum expected cost under this rule, evaluated backwards.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 6.5, p. 136, studies sequential
second-price sales to unit-demand participants. This independent offer model is defined here. -/
def cost {I : Type*} (c p : I → ℝ) (x : ℝ) : List I → ℝ
  | [] => x
  | i::xs => (1 - p i) * cost c p x xs + p i * min (c i) (cost c p x xs)

private def step (c p x : ℝ) := (1 - p) * x + p * min c x

private theorem mono (c p : ℝ) (hp : p ∈ Set.Icc 0 1) : Monotone (step c p) := by
  intro x y le; exact add_le_add (mul_le_mul_of_nonneg_left le (sub_nonneg.mpr hp.2))
    (mul_le_mul_of_nonneg_left (min_le_min_left c le) hp.1)

/-- **Price of examining the dearer offer first.** Let $c≤d$ be two prices, $p,q$ their
independent availability probabilities, and $x$ the fallback cost. The optimal expected
cost with $d$ first minus that with $c$ first is
$q\min\{(1-p)\max(0,x-d),\,p(d-c)\}$. In particular ordering by price is weakly better;
the gain can vanish even for unequal prices when the fallback is cheap or one of the
availability probabilities is zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 6.5, p. 136, considers continuation
opportunities at later auctions. The optional-offer interchange price is proved here. -/
theorem interchange (c d p q x : ℝ) (cd : c ≤ d) (hp : p ∈ Set.Icc 0 1)
    (hq : q ∈ Set.Icc 0 1) :
    let T := fun v a y : ℝ => (1 - a) * y + a * min v y
    T d q (T c p x) - T c p (T d q x)=q * min ((1 - p) * max 0 (x - d)) (p * (d - c)) := by
  intro T; obtain ⟨np, pc⟩ := hp; obtain ⟨nq, qc⟩ := hq
  by_cases low : x ≤ d
  · have cheap : T c p x ≤ x := by
      dsimp [T]; nlinarith [mul_le_mul_of_nonneg_left (min_le_right c x) np]
    have id : T d q x=x := by dsimp [T]; rw [min_eq_right low]; ring
    rw [id, max_eq_left (sub_nonpos.mpr low), mul_zero,
      min_eq_left (mul_nonneg np (sub_nonneg.mpr cd))]
    dsimp only [T]; rw [min_eq_right (cheap.trans low)]; ring
  · have dx := le_of_not_ge low
    have hi : d ≤ T d q x := by
      dsimp [T]; rw [min_eq_left dx]
      nlinarith [mul_nonneg (sub_nonneg.mpr qc) (sub_nonneg.mpr dx)]
    have cc : T c p x=(1 - p) * x + p * c := by dsimp [T]; rw [min_eq_left (cd.trans dx)]
    have dd : T d q x=(1 - q) * x + q * d := by dsimp [T]; rw [min_eq_left dx]
    change (1 - q) * T c p x + q * min d (T c p x) - ((1 - p) * T d q x + p * min c (T d q x))=_
    rw [min_eq_left (cd.trans hi), cc, dd, max_eq_right (sub_nonneg.mpr dx)]
    by_cases e : d ≤ (1 - p) * x + p * c
    · rw [min_eq_left e, min_eq_right (by linarith : p * (d - c) ≤ (1 - p) * (x - d))]; ring
    · rw [min_eq_right (le_of_not_ge e),
        min_eq_left (by linarith : (1 - p) * (x - d) ≤ p * (d - c))]; ring

/-- **Price order minimizes expected procurement cost.** For a unit-demand buyer with
independent optional offers and a fixed fallback, any ordering with nondecreasing prices
has no greater expected cost than any permutation of the same offers. Offer probabilities
may differ or be zero or one, and prices and fallback cost need not be distinct.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 6.5, p. 136, involves sequential sales.
The ordering result for stochastic availability at posted thresholds is proved here. -/
theorem optimal {I : Type*} (c p : I → ℝ) (hp : ∀ i, p i ∈ Set.Icc 0 1) (x : ℝ)
    (l u : List I) (sorted : l.Pairwise (fun i j => c i ≤ c j)) (perm : l.Perm u) :
    cost c p x l ≤ cost c p x u := by
  have bring (a : I) (pre post : List I) (small : ∀ i ∈ pre, c a ≤ c i) :
      cost c p x (a::(pre++post)) ≤ cost c p x (pre++a::post) := by
    induction pre with
    | nil => exact le_rfl
    | cons i pre ih =>
      have ci := small i (by simp)
      have next := ih (fun j h => small j (by simp [h]))
      have e := interchange (c a) (c i) (p a) (p i) (cost c p x (pre++post)) ci (hp a) (hp i)
      have part := mul_nonneg (sub_nonneg.mpr (hp a).2)
        (le_max_left 0 (cost c p x (pre++post) - c i))
      have nn := mul_nonneg (hp i).1 (le_min part
        (mul_nonneg (hp a).1 (sub_nonneg.mpr ci)))
      change step _ _ (step _ _ _) ≤ step _ _ _
      exact (show step (c a) (p a) (step (c i) (p i) _) ≤ step (c i) (p i) (step (c a) (p a) _) by
        exact sub_nonneg.mp (e.symm ▸ nn)).trans ((mono _ _ (hp i)) next)
  induction l generalizing u with
  | nil => have e := perm.symm.eq_nil; simp [e]
  | cons i l ih =>
    obtain ⟨pre, post, rfl⟩ := List.mem_iff_append.mp (perm.mem_iff.mp List.mem_cons_self)
    have rem := (perm.trans List.perm_middle).cons_inv
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp sorted
    apply le_trans ((mono _ _ (hp i)) (ih (pre++post) tail rem)); apply bring
    intro j mem; exact first j (rem.mem_iff.mpr (List.mem_append_left _ mem))

end MathlibExt.GameTheory.PurchaseOrderPremium
