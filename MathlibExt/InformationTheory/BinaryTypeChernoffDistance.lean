/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.InformationTheory.ChernoffInformation
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Fintype.Pi

namespace InformationTheory

open Finset Real MathlibExt.InformationTheory

/-- **Equal-composition binary words minimize the Chernoff coefficient at one half.**
Send either of two binary words of length $n$ containing the same number of ones through
independent uses of one channel with a nonempty finite output alphabet and positive rows.
For the two output laws the Chernoff coefficient $\sum_y P(y)^t Q(y)^{1-t}$ is minimized
at $t=1/2$. Its minimum is the single-use Bhattacharyya affinity raised to the number of
unequal coordinates, where the affinity is the sum of the square roots of the products of
the two channel rows. This does not require any symmetry of the channel itself.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §16.1, Remark 16.2 and (16.3), pp. 315–316, identify the optimum at one half
for equal-composition binary words on the Chernoff interval $[0,1]$. This formalization expresses
the coefficient as a power of the row affinity at the optimum and proves the lower bound for
every real parameter when the rows are positive.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem binary_type_chernoff_distance {Y : Type*} [Fintype Y] [Nonempty Y]
    (W : Bool → Y → ℝ) (hp : ∀ x y, 0 < W x y) (hn : ∀ x, ∑ y, W x y = 1)
    {n : ℕ} (u v : Fin n → Bool)
    (eq : (univ.filter (fun i => u i = true)).card = (univ.filter (fun i => v i = true)).card) :
    let P := fun (w : Fin n → Bool) (y : Fin n → Y) => ∏ i, W (w i) (y i)
    let B := ∑ y, √(W false y*W true y)
    let d := (univ.filter fun i => u i ≠ v i).card
    chernoffCoeff (P u) (P v) (1/2) = B^d ∧ ∀ t : ℝ,
      B^d ≤ chernoffCoeff (P u) (P v) t := by
  classical
  intro P B d
  let S := univ.filter fun i : Fin n => u i=false ∧ v i=true
  let T := univ.filter fun i : Fin n => u i=true ∧ v i=false
  let H := univ.filter fun i : Fin n => u i=true ∧ v i=true
  have dis : Disjoint S T := disjoint_left.mpr fun _ h k => by
    have a := (mem_filter.mp h).2.1; have b := (mem_filter.mp k).2.1; simp_all
  have c : S.card=T.card := by
    have e : T ∪ H = univ.filter (fun i => u i = true) := by
      ext i; cases a : u i <;> cases b : v i <;> simp [T,H,a,b]
    have f : S ∪ H = univ.filter (fun i => v i = true) := by
      ext i; cases a : u i <;> cases b : v i <;> simp [S,H,a,b]
    have tH : Disjoint T H := disjoint_left.mpr fun _ h k => by
      have a := (mem_filter.mp h).2.2; have b := (mem_filter.mp k).2.2; simp_all
    have sH : Disjoint S H := disjoint_left.mpr fun _ h k => by
      have a := (mem_filter.mp h).2.1; have b := (mem_filter.mp k).2.1; simp_all
    rw [← e,← f,card_union_of_disjoint tH,card_union_of_disjoint sH] at eq; omega
  have dc : d=S.card+T.card := by
    have e : univ.filter (fun i => u i ≠ v i) = S ∪ T := by
      ext i; cases a : u i <;> cases b : v i <;> simp [S,T,a,b]
    exact (congrArg card e).trans (card_union_of_disjoint dis)
  let Z := fun a b t => chernoffCoeff (W a) (W b) t
  have Z0 a b t : 0 < Z a b t := sum_pos
    (fun i _ => mul_pos (rpow_pos_of_pos (hp _ _) _) (rpow_pos_of_pos (hp _ _) _)) univ_nonempty
  have self a t : Z a a t = 1 := by
    dsimp [Z,chernoffCoeff]; simp_rw [← rpow_add (hp _ _),add_sub_cancel, rpow_one]; exact hn a
  have product (t : ℝ) : chernoffCoeff (P u) (P v) t = (Z false true t*Z true false t)^S.card := by
    dsimp only [chernoffCoeff,P]
    simp_rw [← Real.finsetProd_rpow _ _ (fun i _ => (hp _ _).le),← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i y => W (u i) y^t*W (v i) y^(1-t))]
    change (∏ i, Z (u i) (v i) t) = _
    have e i : Z (u i) (v i) t = (if i ∈ S then Z false true t else 1)*
        (if i ∈ T then Z true false t else 1) := by
      cases a : u i <;> cases b : v i <;> simp [S,T,a,b,self]
    simp_rw [e]; rw [prod_mul_distrib]; simp [← c,mul_pow]
  have half : Z false true (1/2) = B := chernoffCoeff_half (fun y => (hp _ y).le)
  have rev : Z true false (1/2) = B := by
    dsimp only [Z]; rw [chernoffCoeff_half (fun y => (hp true y).le)]
    dsimp [B,MathlibExt.Quantum.ClassicalFuchsVanDeGraaf.bhattacharyyaCoeff]
    simp_rw [mul_comm (W true _)]
  have B0 : 0 ≤ B := sum_nonneg fun y _ => sqrt_nonneg _
  have pair (t : ℝ) : B^2 ≤ Z false true t * Z true false t := by
    let a := fun y => W false y^t * W true y^(1-t)
    let b := fun y => W true y^t * W false y^(1-t)
    have h (y) : a y*b y = W false y*W true y := by
      dsimp [a,b]; calc _ = (W false y^t*W false y^(1-t))*(W true y^t*W true y^(1-t)) := by ring
                        _ = _ := by simp_rw [← rpow_add (hp _ _),add_sub_cancel,rpow_one]
    have ap y : 0 ≤ a y := mul_nonneg (rpow_nonneg (hp _ _).le _) (rpow_nonneg (hp _ _).le _)
    have bp y : 0 ≤ b y := mul_nonneg (rpow_nonneg (hp _ _).le _) (rpow_nonneg (hp _ _).le _)
    have sq := sum_mul_sq_le_sq_mul_sq univ (fun y => √(a y)) (fun y => √(b y))
    change (∑ y, √(W false y*W true y))^2 ≤ (∑ y, a y)*∑ y, b y
    simpa only [← sqrt_mul (ap _),h,sq_sqrt (ap _),sq_sqrt (bp _)] using sq
  rw [dc,← c,pow_add,← mul_pow]; constructor
  · rw [product,half,rev]
  · intro t; rw [product]; exact pow_le_pow_left₀ (mul_nonneg B0 B0) (by simpa [sq] using pair t) _

end InformationTheory
