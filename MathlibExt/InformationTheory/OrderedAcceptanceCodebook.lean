/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Pi
import MathlibExt.InformationTheory.RandomCodingBound
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators ENNReal

namespace InformationTheory
namespace OrderedAcceptance

variable {X Y : Type*}

private def firstHit (T : X → Bool) : (m : ℕ) → (Fin m → X) → Option (Fin m) :=
  Nat.rec (motive := fun m => (Fin m → X) → Option (Fin m)) (fun _ => none)
    (fun _ rec c => if T (c 0) then some 0 else (rec (fun i => c i.succ)).map Fin.succ)

variable [Fintype X]

private noncomputable def bookMean (p : PMF X) (m : ℕ) (f : (Fin m → X) → ℝ) : ℝ :=
  ∑ c : Fin m → X, (∏ i, (p (c i)).toReal) * f c

private noncomputable def total (p : PMF X) (g : X → ℝ) : ℝ :=
  ∑ x, (p x).toReal * g x

private noncomputable def accepted (p : PMF X) (g : X → ℝ) (T : X → Bool) : ℝ :=
  ∑ x, (p x).toReal * (if T x then g x else 0)

private noncomputable def rejected (p : PMF X) (T : X → Bool) : ℝ :=
  ∑ x, if T x then 0 else (p x).toReal

private noncomputable def win (p : PMF X) (g : X → ℝ) (T : X → Bool)
    {m : ℕ} (j : Fin m) : ℝ :=
  bookMean p m fun c => if firstHit T m c = some j then g (c j) else 0

private noncomputable def lose (p : PMF X) (g : X → ℝ) (T : X → Bool)
    {m : ℕ} (j : Fin m) : ℝ :=
  bookMean p m fun c => if firstHit T m c = some j then 0 else g (c j)

private noncomputable def testCost (p : PMF X) (g : X → ℝ) (T : X → Bool) (t : ℝ) : ℝ :=
  total p g - accepted p g T + t * accepted p (fun _ => 1) T

private theorem mean_const (p : PMF X) (m : ℕ) (v : ℝ) :
    bookMean p m (fun _ => v) = v := by
  classical
  have h : (∑ c : Fin m → X, ∏ i, (p (c i)).toReal) = 1 :=
    MathlibExt.InformationTheory.RandomCodingBound.sum_blockInputProb p m
  rw [bookMean, ← Finset.sum_mul, h, one_mul]

private theorem split_books {n : ℕ} (f : (Fin (n + 1) → X) → ℝ) :
    (∑ c, f c) = ∑ x, ∑ d : Fin n → X, f (Fin.cons x d) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => X)).sum_comp f,
    Fintype.sum_prod_type]; rfl

private theorem mean_head (p : PMF X) {n : ℕ} (f : (Fin (n + 1) → X) → ℝ) :
    bookMean p (n + 1) f =
      ∑ x, (p x).toReal * bookMean p n (fun d => f (Fin.cons x d)) := by
  classical
  unfold bookMean
  rw [split_books]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

omit [Fintype X] in
private theorem hit_zero (T : X → Bool) {n : ℕ} (x : X) (d : Fin n → X) :
    firstHit T (n + 1) (Fin.cons x d) = some 0 ↔ T x = true := by
  change (if T x then some 0 else (firstHit T n d).map Fin.succ) = some 0 ↔ _
  cases hx : T x <;> cases hd : firstHit T n d <;> simp

omit [Fintype X] in
private theorem hit_succ (T : X → Bool) {n : ℕ} (x : X)
    (d : Fin n → X) (j : Fin n) :
    firstHit T (n + 1) (Fin.cons x d) = some j.succ ↔
      T x = false ∧ firstHit T n d = some j := by
  change (if T x then some 0 else (firstHit T n d).map Fin.succ) = some j.succ ↔ _
  cases hx : T x <;> cases hd : firstHit T n d <;> simp [Ne.symm (Fin.succ_ne_zero j)]

private theorem win_zero (p : PMF X) (g : X → ℝ) (T : X → Bool) (n : ℕ) :
    win p g T (0 : Fin (n + 1)) = accepted p g T := by
  unfold win accepted
  rw [mean_head]
  simp only [hit_zero, Fin.cons_zero, mean_const]

private theorem win_succ (p : PMF X) (g : X → ℝ) (T : X → Bool)
    {n : ℕ} (j : Fin n) :
    win p g T j.succ = rejected p T * win p g T j := by
  classical
  unfold win rejected
  rw [mean_head, Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases hx : T x <;> simp [hit_succ, hx, Fin.cons_succ, mean_const]

private theorem win_eq (p : PMF X) (g : X → ℝ) (T : X → Bool) {m : ℕ} (j : Fin m) :
    win p g T j = accepted p g T * rejected p T ^ j.val := by
  induction m with
  | zero => exact j.elim0
  | succ n ih =>
    refine Fin.cases (motive := fun i : Fin (n + 1) =>
      win p g T i = accepted p g T * rejected p T ^ i.val) ?_ ?_ j
    · simpa using win_zero p g T n
    · intro i
      rw [win_succ, ih i]
      simp only [Fin.val_succ, pow_succ]
      ring

private theorem lose_add_win (p : PMF X) (g : X → ℝ) (T : X → Bool)
    {m : ℕ} (j : Fin m) :
    lose p g T j + win p g T j = total p g := by
  classical
  unfold lose win bookMean total
  rw [← Finset.sum_add_distrib]
  calc
    _ = ∑ c : Fin m → X, (∏ i, (p (c i)).toReal) * g (c j) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      by_cases h : firstHit T m c = some j <;> simp [h]
    _ = _ := MathlibExt.InformationTheory.RandomCodingBound.sum_prod_mul_apply
      (fun x => (p x).toReal)
      (MathlibExt.InformationTheory.GallagerExponent.sum_toReal_eq_one p) j g

private theorem reject_add_pass (p : PMF X) (T : X → Bool) :
    rejected p T + accepted p (fun _ => 1) T = 1 := by
  unfold rejected accepted
  rw [← Finset.sum_add_distrib]
  apply Eq.trans _ (MathlibExt.InformationTheory.GallagerExponent.sum_toReal_eq_one p)
  refine Finset.sum_congr rfl fun x _ => ?_
  cases T x <;> simp

private theorem ranks (m : ℕ) :
    (∑ j : Fin m, (j.val : ℝ)) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  induction m with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    change (∑ j : Fin n, (j.val : ℝ)) + (n : ℝ) = _
    rw [ih, Nat.cast_succ]
    ring

private theorem sum_affine (n : ℕ) (v z : ℝ) :
    (∑ j : Fin (n + 1), (v + (j.val : ℝ) * z)) =
      ((n : ℝ) + 1) * (v + (n : ℝ) / 2 * z) := by
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ranks]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_succ]
  ring

private theorem reject_pow {r u : ℝ} (hr : 0 ≤ r) (h : r + u = 1) (j : ℕ) :
    1 - (j : ℝ) * u ≤ r ^ j := by
  induction j with
  | zero => simp
  | succ k ih =>
    have hh := mul_le_mul_of_nonneg_right ih hr
    have hk : 0 ≤ (k : ℝ) * u ^ 2 := mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)
    have he : r = 1 - u := by linarith
    rw [pow_succ, Nat.cast_succ]
    -- Replace the final factor, not the base of the kth power.
    calc
      1 - ((k : ℝ) + 1) * u ≤ (1 - (k : ℝ) * u) * r := by
        rw [he]
        nlinarith only [hk]
      _ ≤ r ^ k * r := hh

private theorem output_bound (p : PMF X) (g : X → ℝ) (hg : ∀ x, 0 ≤ g x)
    (T : X → Bool) (n : ℕ) :
    (∑ j : Fin (n + 1), lose p g T j) ≤
      ((n : ℝ) + 1) * testCost p g T ((n : ℝ) / 2 * total p g) := by
  let v := total p g
  let a := accepted p g T
  let u := accepted p (fun _ => 1) T
  let r := rejected p T
  have ha : 0 ≤ a := by
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg ENNReal.toReal_nonneg (by split <;> simp_all)
  have hu : 0 ≤ u := by
    apply Finset.sum_nonneg
    intro x _
    exact mul_nonneg ENNReal.toReal_nonneg (by split <;> norm_num)
  have hr : 0 ≤ r := by
    apply Finset.sum_nonneg
    intro x _
    split
    · exact le_rfl
    · exact ENNReal.toReal_nonneg
  have hav : a ≤ v := by
    apply Finset.sum_le_sum
    intro x _
    apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
    split
    · exact le_rfl
    · exact hg x
  have hru : r + u = 1 := reject_add_pass p T
  calc
    _ ≤ ∑ j : Fin (n + 1), ((v - a) + (j.val : ℝ) * (u * v)) := by
      refine Finset.sum_le_sum fun j _ => ?_
      have he : lose p g T j + a * r ^ j.val = v := by
        simpa only [win_eq] using lose_add_win p g T j
      have hb := mul_le_mul_of_nonneg_left (reject_pow hr hru j.val) ha
      have hscale := mul_le_mul_of_nonneg_left hav
        (mul_nonneg (Nat.cast_nonneg j.val : 0 ≤ (j.val : ℝ)) hu)
      nlinarith only [he, hb, hscale]
    _ = _ := by
      rw [sum_affine]
      change ((n : ℝ) + 1) * (v - a + (n : ℝ) / 2 * (u * v)) =
        ((n : ℝ) + 1) * (v - a + ((n : ℝ) / 2 * v) * u)
      ring

-- This identity keeps the optimizer meaningful even when an output has
-- zero marginal probability. There is no information-density division.
private theorem cost_sum (p : PMF X) (g : X → ℝ) (T : X → Bool) (t : ℝ) :
    testCost p g T t = ∑ x, (p x).toReal * (if T x then t else g x) := by
  unfold testCost total accepted
  rw [← Finset.sum_sub_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  cases T x <;> simp; ring

private theorem threshold_minimizes (p : PMF X) (g : X → ℝ) (t : ℝ) (T : X → Bool) :
    testCost p g (fun x => decide (t < g x)) t ≤ testCost p g T t := by
  classical
  rw [cost_sum, cost_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  by_cases h : t < g x <;> cases T x <;> simp [h] <;> linarith

end OrderedAcceptance

open OrderedAcceptance

private theorem book_bound {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) (E : X → Y → Bool) (n : ℕ) :
    let g := fun y x => ((W x) y).toReal
    let T := fun y x => E x y
    (∑ j : Fin (n + 1), ∑ y, lose p (g y) (T y) j) / ((n : ℝ) + 1) ≤
      ∑ y, testCost p (g y) (T y) ((n : ℝ) / 2 * total p (g y)) := by
  dsimp only
  apply (div_le_iff₀ (by positivity : 0 < (n : ℝ) + 1)).mpr
  rw [Finset.sum_comm, mul_comm (∑ _, _) _, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  exact OrderedAcceptance.output_bound p (fun x => ((W x) y).toReal)
    (fun _ => ENNReal.toReal_nonneg) (fun x => E x y) n

/-- **Earlier passing entries determine an ordered codebook's decoding error.**
On finite alphabets draw $n+1$ input words independently with law $p$ and send a uniform
message through $W$. For any binary acceptance rule, decode to its first passing index,
counting no match as an error. At zero-based position $j$, the success mass on output $y$
is the accepted true-pair mass times the independent rejection probability to power $j$.
Average error is at most true-pair rejection plus $n/2$ times independent-pair acceptance.
The latter bound is minimized by accepting when the likelihood exceeds $n/2$ times the
output marginal, with no division at zero-probability outputs.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Part IV, Exercise IV.5, (IV.3), p. 461, asks for the first-passing rule's
error bound and its optimizing threshold. The exact finite rank-specific success identity
and division-free form are proved here.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem ordered_acceptance_codebook {X Y : Type*} [Fintype X] [Fintype Y]
    (p : PMF X) (W : X → PMF Y) (E : X → Y → Bool) (n : ℕ) :
    let hit := fun y => Nat.rec (motive := fun m => (Fin m → X) → Option (Fin m))
      (fun _ => none) (fun _ rec c => if E (c 0) y then some 0 else
        (rec (fun i => c i.succ)).map Fin.succ) (n+1)
    let mass := fun (c : Fin (n+1) → X) => ∏ i,(p (c i)).toReal
    let w := fun x y => ((W x) y).toReal
    let out := fun y => ∑ x,(p x).toReal*w x y
    let accept := fun (T : X → Y → Bool) y => ∑ x,(p x).toReal*(if T x y then w x y else 0)
    let bound := fun (T : X → Y → Bool) => ∑ y, (out y - accept T y +
      ((n:ℝ)/2*out y)*∑ x,(p x).toReal*(if T x y then 1 else 0))
    (∀ j : Fin (n+1), ∀ y, (∑ c, mass c*(if hit y c=some j then w (c j) y else 0)) =
      accept E y * (∑ x, if E x y then 0 else (p x).toReal)^j.val) ∧
      ((∑ j : Fin (n+1),∑ y,∑ c,mass c*(if hit y c=some j then 0 else w (c j) y)) /
        ((n:ℝ)+1) ≤ bound E) ∧ bound (fun x y => decide ((n:ℝ)/2*out y < w x y)) ≤ bound E := by
  intro hit mass w out accept bound
  refine ⟨fun j y => win_eq p (fun x => w x y) (fun x => E x y) j,
    book_bound p W E n,?_⟩
  apply Finset.sum_le_sum;intro y _
  exact threshold_minimizes p (fun x => w x y) ((n:ℝ)/2*out y) (fun x => E x y)

end InformationTheory
