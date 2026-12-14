/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Unique longer exchangeable panels from an absent count

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan models sampling with finite random seeds. The anchored
reconstruction of longer exchangeable row laws is derived here.
-/

@[expose] public section

namespace MathlibExt.Probability.HoleAnchoredPanelExtension

private def pre (w : ℕ → ℝ) (i d : ℕ) :=
  Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ 0) (fun _ L j ↦ w j-L (j+1)) d i

private def post (w : ℕ → ℝ) (r d : ℕ) : ℝ := Nat.rec 0 (fun k h ↦ w (r+k)-h) d

private def step (w : ℕ → ℝ) (r i : ℕ) : ℝ :=
  if i≤r then pre w i (r-i) else post w r (i-r)

private theorem split (w : ℕ → ℝ) (r i : ℕ) : step w r i+step w r (i+1)=w i := by
  by_cases lt : i < r
  · have e : r-i=(r-(i+1))+1 := by omega
    simp only [step,ite_eq_left lt.le,ite_eq_left (show i+1≤r by omega),e,pre]; ring
  · have hi : r ≤ i := by omega
    have here : step w r i=post w r (i-r) := by
      rcases hi.eq_or_lt with h|h
      · subst i; simp [step,pre,post]
      · simp [step,not_le.mpr h]
    rw [here]; simp only [step,ite_eq_right (show ¬i+1≤r by omega)]
    rw [show i+1-r=(i-r)+1 by omega]; change _+(w (r+(i-r))-_)=_
    rw [show r+(i-r)=i by omega]; dsimp only [post]; ring

/-- **Anchored continuation of exchangeable binary word weights across extra draws.**
At one length, $w_i$ is the weight of each individual word with $i$ ones, not the
whole count-layer mass. To add a draw, put zero at the chosen index $r$ in the new row.
Solve outward to both ends by subtracting the newly computed adjacent weight from the
old one. Iterate for the requested number of extra draws. Negative results are kept:
they are certificates that the requested continuation cannot be a probability law when
the original row has a hole at $r$. Only the finite range through the panel length is used.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan formulates samplers using finite seeds. The hole-anchored
continuation of count-symmetric word laws is defined here. -/
def continuation (r : ℕ) (w : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0 => w
  | k+1 => fun i ↦
    let v := continuation r w k
    if i≤r then
      Nat.rec (motive := fun _ ↦ ℕ → ℝ) (fun _ ↦ 0)
        (fun _ L j ↦ v j-L (j+1)) (r-i) i
    else Nat.rec 0 (fun d h ↦ v (r+d)-h) (i-r)

private def down (h : ℕ → ℝ) (i : ℕ) := h i+h (i+1)

private def remove : ℕ → (ℕ → ℝ) → ℕ → ℝ
  | 0,h => h
  | k+1,h => remove k (down h)

private theorem firstChild {n r : ℕ} (rn : r ≤ n) (w h : ℕ → ℝ)
    (marg : ∀ i, i ≤ n → down h i = w i) (hole : h r = 0) :
    ∀ i,i≤n+1 → h i=step w r i := by
  have L : ∀ d i : ℕ,i+d=r → h i=step w r i := by
    intro d; induction d with
    | zero =>
      intro i e; have eq : i=r := by omega
      subst i; simp [step,pre,hole]
    | succ d ih =>
      intro i e; have adj := ih (i+1) (by omega)
      have s := split w r i; have m := marg i (by omega); dsimp [down] at m; linarith
  have R : ∀ d : ℕ,r+d≤n+1 → h (r+d)=step w r (r+d) := by
    intro d; induction d with
    | zero => intro _; simp [step,pre,hole]
    | succ d ih =>
      intro e; have adj := ih (by omega); have s := split w r (r+d)
      have m := marg (r+d) (by omega); dsimp [down] at m
      rw [show r+(d+1)=r+d+1 by omega]; linarith
  intro i hi; rcases le_total i r with le|le
  · exact L (r-i) i (by omega)
  · simpa [Nat.add_sub_of_le le] using R (i-r) (by omega)

/-- **One impossible count makes every longer exchangeable extension unique, if it exists.**
Take a count-symmetric row of individual word weights through length $n$.
At some index $r$ the weight is zero. For any proposed enlargement by $k$ positions,
the anchor selects a signed continuation; unrestricted signed extensions need not be
unique. Deleting the extra positions gives back the known weights. Every
nonnegative candidate giving those marginals must equal it at every index through $n+k$.
Consequently nonnegativity of just the final computed row decides feasibility; it is not
necessary to test every intermediate row. Deleting a position adds two adjacent per-word
weights, so a normalized initial row needs no additional normalization in an extension.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.4, Definition 3.29, p. 71. Vadhan models sampling with finite random seeds. The
unique-continuation test for an exchangeable panel with an impossible count is derived here. -/
theorem recover (n r : ℕ) (rn : r ≤ n) (w : ℕ → ℝ) (hole : w r = 0) (k : ℕ) :
    let drop := fun h : ℕ → ℝ ↦ ((fun f : ℕ → ℝ ↦ fun i ↦ f i+f (i+1))^[k]) h
    (∀ i, drop (continuation r w k) i=w i) ∧
      (∀ h : ℕ → ℝ,(∀ i,i≤n+k → 0≤h i) →
        ((∀ i,i≤n → drop h i=w i) ↔ ∀ i,i≤n+k → h i=continuation r w k i)) := by
  have asIter (d : ℕ) (h : ℕ → ℝ) : down^[d] h=remove d h := by
    induction d generalizing h with
    | zero => rfl
    | succ d ih => exact ih (down h)
  have correct (d : ℕ) : remove d (continuation r w d)=w := by
    induction d with
    | zero => rfl
    | succ d ih =>
      change remove d (down (step (continuation r w d) r))=w
      have e : down (step (continuation r w d) r)=continuation r w d := funext (split _ r)
      rwa [e]
  have unique (d : ℕ) (h : ℕ → ℝ) (pr : ∀ i,i≤n+d → 0≤h i)
      (m : ∀ i,i≤n → remove d h i=w i) : ∀ i,i≤n+d → h i=continuation r w d i := by
    induction d generalizing h with
    | zero => exact fun i hi ↦ m i (by omega)
    | succ d ih =>
      have pr' (i : ℕ) (le : i≤n+d) : 0≤down h i := add_nonneg (pr _ (by omega)) (pr _ (by omega))
      have lower := ih (down h) pr' m
      have atR : continuation r w d r=0 := by cases d <;> simp [continuation,hole]
      have eq := lower r (by omega); dsimp only [down] at eq; rw [atR] at eq
      have z : h r=0 := by
        have h₁ := pr r (by omega); have h₂ := pr (r+1) (by omega); linarith
      exact firstChild (n:=n+d) (by omega) _ h lower z
  have localize (d m : ℕ) (h f : ℕ → ℝ) (eq : ∀ i,i≤m+d → h i=f i) :
      ∀ i,i≤m → remove d h i=remove d f i := by
    induction d generalizing h f with
    | zero => exact fun i hi ↦ eq i (by omega)
    | succ d ih =>
      apply ih (down h) (down f); intro i le; dsimp only [down]
      rw [eq i (by omega),eq (i+1) (by omega)]
  intro drop; change (∀ i,(down^[k] (continuation r w k)) i=w i) ∧ _
  refine ⟨fun i ↦ by rw [asIter,correct],?_⟩
  intro h pr; change (∀ i,i≤n → (down^[k] h) i=w i) ↔ _; rw [asIter]
  exact ⟨unique k h pr,fun eq i hi ↦ (localize k n _ _ eq i hi).trans (congrFun (correct k) i)⟩

end MathlibExt.Probability.HoleAnchoredPanelExtension
