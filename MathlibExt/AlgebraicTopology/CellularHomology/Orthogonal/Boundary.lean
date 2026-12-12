/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic.Abel

/-!
# The signed cellular boundary for special orthogonal groups

Group the positive indices of a decreasing cell word in pairs $(2i,2i-1)$. There are four
possibilities per pair, plus an optional unpaired highest odd index. Coefficients are read at
the *target* word: its lower slot receives the upper coefficient with the odd index absent.
-/

@[expose] public noncomputable section

namespace OrthogonalCells

inductive Slot | empty | lower | upper | both deriving DecidableEq

instance slotFinite : Fintype Slot := ⟨{.empty,.lower,.upper,.both}, by intro x; cases x <;> decide⟩
inductive Shape | unit | single (j : ℕ) (tail : Shape) | pair (j : ℕ) (tail : Shape)

def Cell : Shape → Type
  | .unit => Unit
  | .single _ t => Bool × Cell t
  | .pair _ t => Slot × Cell t

instance cellDec : (s : Shape) → DecidableEq (Cell s)
  | .unit => inferInstanceAs (DecidableEq Unit)
  | .single _ t => letI := cellDec t; inferInstanceAs (DecidableEq (Bool × Cell t))
  | .pair _ t => letI := cellDec t; inferInstanceAs (DecidableEq (Slot × Cell t))

instance cellFinite : (s : Shape) → Fintype (Cell s)
  | .unit => inferInstanceAs (Fintype Unit)
  | .single _ t => letI := cellFinite t; inferInstanceAs (Fintype (Bool × Cell t))
  | .pair _ t => letI := cellFinite t; inferInstanceAs (Fintype (Slot × Cell t))

def pairs : ℕ → Shape | 0 => .unit | k+1 => .pair k (pairs k)

abbrev odd (k : ℕ) := pairs k

abbrev even (k : ℕ) := Shape.single k (pairs k)

abbrev oddIndex (j : ℕ) := 2*j+1
abbrev evenIndex (j : ℕ) := 2*j+2

def labels : (s : Shape) → Cell s → List ℕ
  | .unit, _ => []
  | .single j t, (b,c) => if b then oddIndex j :: labels t c else labels t c
  | .pair j t, (p,c) => match p with
    | .empty => labels t c
    | .lower => oddIndex j :: labels t c
    | .upper => evenIndex j :: labels t c
    | .both => evenIndex j :: oddIndex j :: labels t c

abbrev weight (s : Shape) (c : Cell s) : ℤ := (labels s c).sum
abbrev V (s : Shape) := Cell s → ℤ

def degree (s : Shape) (n : ℤ) : Submodule ℤ (V s) where
  carrier := {x | ∀ c, weight s c ≠ n → x c = 0}
  zero_mem' := by simp
  add_mem' := by intro x y hx hy c h; exact (congrArg₂ (·+·) (hx c h) (hy c h)).trans (zero_add _)
  smul_mem' := by intro z x hx c h; change z * x c = _; rw [hx c h, mul_zero]

abbrev tailAt {α β : Type*} (x : α × β → ℤ) (a : α) : β → ℤ := fun b => x (a,b)

/-- **Half the signed boundary on orthogonal cell words.** In a paired slot the even
index drops to the odd one with coefficient one; no term occurs when both are present. The
remaining suffix boundary acquires a minus sign after an odd-dimensional prefix, including
a full pair. Doubling this operator gives the integral incidence coefficients.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
author's online edition, §3.D, Proposition 3D.3, printed pp. 299–300, for the signed boundary
of the decreasing cell words. The half-boundary coordinates are derived here. -/
def half : (s : Shape) → V s → V s
  | .unit, _, _ => 0
  | .single _ t, x, (b,c) => if b then -half t (tailAt x true) c else half t (tailAt x false) c
  | .pair _ t, x, (p,c) => match p with
    | .empty => half t (tailAt x .empty) c
    | .lower => x (.upper,c) - half t (tailAt x .lower) c
    | .upper => half t (tailAt x .upper) c
    | .both => -half t (tailAt x .both) c

lemma half_add (s : Shape) (x y : V s) : half s (x+y) = half s x + half s y := by
  induction s with
  | unit => rfl
  | single j t ih =>
    have H (a : Bool) (c : Cell t) : half t (tailAt (x+y) a) c =
        half t (tailAt x a) c + half t (tailAt y a) c := congrFun (ih _ _) c
    funext (b,c); change _ = half _ x (b,c) + half _ y (b,c)
    cases b <;> simp [half, H, add_comm]
  | pair j t ih =>
    have H (a : Slot) (c : Cell t) : half t (tailAt (x+y) a) c =
        half t (tailAt x a) c + half t (tailAt y a) c := congrFun (ih _ _) c
    funext (p,c); change _ = half _ x (p,c) + half _ y (p,c)
    have hxy : (x+y) (.upper,c) = x (.upper,c) + y (.upper,c) := rfl
    cases p <;> simp [half, H, hxy] <;> abel

def halfMap (s : Shape) : V s →ₗ[ℤ] V s :=
  AddMonoidHom.toIntLinearMap (AddMonoidHom.mk' (half s) (half_add s))

lemma square (s : Shape) (x : V s) : half s (half s x) = 0 := by
  induction s with
  | unit => rfl
  | single j t ih =>
    funext (b,c); cases b
    · exact congrFun (ih _) c
    · change -(halfMap t (-half t (tailAt x true)) c) = 0
      rw [map_neg]; change - -half t (half t _) c = 0; rw [ih]; simp
  | pair j t ih =>
    funext (p,c); cases p with
    | empty | upper => exact congrFun (ih _) c
    | lower => change half t (tailAt x .upper) c - halfMap t
                 (tailAt x .upper - half t (tailAt x .lower)) c = 0
               rw [map_sub]; change _ - (_ - half t (half t _) c) = 0; rw [ih]; simp [halfMap]
    | both => change -(halfMap t (-half t (tailAt x .both)) c) = 0
              rw [map_neg]; change - -half t (half t _) c = 0; rw [ih]; simp

def bitDim (j : ℕ) (b : Bool) : ℤ := if b then oddIndex j else 0
def slotDim (j : ℕ) : Slot → ℤ
  | .empty => 0 | .lower => oddIndex j | .upper => evenIndex j | .both => evenIndex j + oddIndex j

lemma weight_single (j t b c) : weight (.single j t) (b,c) = bitDim j b + weight t c := by
  cases b <;> simp [weight, labels, bitDim]

lemma weight_pair (j t p c) : weight (.pair j t) (p,c) = slotDim j p + weight t c := by
  cases p <;> simp [weight, labels, slotDim, add_assoc]

lemma bit_grade (j t b n) {x : V (.single j t)} (hx : x ∈ degree _ n) :
    tailAt x b ∈ degree t (n - bitDim j b) := fun c h => hx (b,c) (by rw [weight_single]; omega)

lemma slot_grade (j t p n) {x : V (.pair j t)} (hx : x ∈ degree _ n) :
    tailAt x p ∈ degree t (n - slotDim j p) := fun c h => hx (p,c) (by rw [weight_pair]; omega)

lemma half_grade (s : Shape) (n : ℤ) {x : V s} (hx : x ∈ degree s n) :
    half s x ∈ degree s (n-1) := by
  induction s generalizing n with
  | unit => intro c _; rfl
  | single j t ih =>
    rintro ⟨b,c⟩ h; rw [weight_single] at h
    have e := ih _ (bit_grade j t b n hx) c (by omega)
    cases b <;> simp [half, e]
  | pair j t ih =>
    rintro ⟨p,c⟩ h; rw [weight_pair] at h
    have e := ih _ (slot_grade j t p n hx) c (by omega)
    cases p <;> simp only [half, e, sub_zero, neg_zero]
    apply hx; rw [weight_pair]; simp only [slotDim, evenIndex, oddIndex] at h ⊢; omega

end OrthogonalCells
