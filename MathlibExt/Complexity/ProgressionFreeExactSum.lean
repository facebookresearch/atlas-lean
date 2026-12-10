/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Additive.AP.Three.Behrend
public import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open Finset
open scoped BigOperators

private lemma repr {D} (hp : 0 < D) (r x : ℕ) (hx : x < (2 * D) ^ r) :
    ∃ v : Fin r → ℕ, (∀ i, v i < 2*D) ∧ Behrend.map (2*D) v = x := by
  induction r generalizing x with
  | zero => exact ⟨Fin.elim0,fun i => Fin.elim0 i,by simp at hx; simp [hx]⟩
  | succ r ih =>
    have h : x/(2*D) < (2*D)^r :=
      (Nat.div_lt_iff_lt_mul (by omega)).mpr (by simpa [pow_succ] using hx)
    obtain ⟨v,small,eq⟩ := ih _ h
    refine ⟨Fin.cons (x%(2*D)) v,fun i => Fin.cases (Nat.mod_lt _ (by omega)) small i,?_⟩
    rw [Behrend.map_succ']; simp [eq,Function.comp_def,Nat.mul_comm (x / _) _,Nat.mod_add_div]

/-- **Progression-free messages for three-party exact sum.** For positive $D$ and any natural
$r$, integers from zero up to but not including $(2D)^r$ can be colored with at most
$2^r(rD^2+1)$ colors so that three equally spaced integers of one color must coincide.
For a target $N$ with $5N<(2D)^r$ and inputs $x,y,z\in\{0,\ldots,N\}$, the player seeing
$y,z$ sends one color; the players seeing $x,z$ and $x,y$ each send one equality bit. Both
bits are true exactly when $x+y+z=N$. Taking $D=2^r$ gives a message of $O(r)$ bits on an
interval of length $2^{r(r+1)}$. All subtractions in the displayed test are on nonnegative
integer differences under the indicated bounds.

Source: A. Rao and A. Yehudayoff,
[*Communication Complexity*](https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf),
author draft dated 2016-02-22, Chapter 4, Theorem 4.2 and its protocol, pp. 54–56.
The finite range and offsets make all three color arguments nonnegative. -/
theorem progression_free_exact_sum (r D : ℕ) (hp : 0 < D) :
    ∃ C : ℕ → (Fin r → Bool) × Fin (r*D^2+1),
      (∀ a b c : ℕ, a < (2*D)^r → b < (2*D)^r → c < (2*D)^r → a+c=b+b →
        C a = C b → C b = C c → a = c) ∧
      ∀ N x y z : ℕ, 5*N < (2*D)^r → x ≤ N → y ≤ N → z ≤ N →
        ((C (3*N+y-z) = C (4*N-x-2*z) ∧ C (3*N+y-z) = C (2*N+x+2*y)) ↔ x+y+z=N) := by
  classical
  let v (x : ℕ) : Fin r → ℕ := if h : x < (2*D)^r then (repr hp r x h).choose else 0
  have v_ok x (hx : x < (2 * D) ^ r) : (∀ i, v x i < 2*D) ∧ Behrend.map (2*D) (v x) = x := by
    dsimp only [v]; rw [dite_eq_left hx]; exact (repr hp r x hx).choose_spec
  let flag (x : ℕ) (i : Fin r) := decide (D ≤ v x i)
  let hi (x : ℕ) (i : Fin r) := if flag x i then D else 0
  let lo (x : ℕ) (i : Fin r) := v x i - hi x i
  have decomp x : v x = hi x + lo x := by
    funext i; simp only [Pi.add_apply,lo,hi,flag,decide_eq_true_eq]; split <;> omega
  have low x i : lo x i < D := by
    by_cases h : x < (2*D)^r
    · have b := (v_ok x h).1 i
      by_cases e : D ≤ v x i <;> simp only [lo,hi,flag,e,decide_true,decide_false,ite_true,
        Bool.false_eq_true,ite_false,Nat.sub_zero] <;> omega
    · simp [lo,hi,flag,v,h,hp]
  let norm x := ∑ i, (lo x i)^2
  have small x : norm x ≤ r*D^2 := by
    calc _ ≤ ∑ _i : Fin r, D^2 := sum_le_sum fun i _ => Nat.pow_le_pow_left (low x i).le _
         _ = _ := by simp
  let C (x : ℕ) : (Fin r → Bool) × Fin (r*D^2+1) := ⟨flag x,⟨norm x,Nat.lt_succ_of_le (small x)⟩⟩
  have ap (a b c : ℕ) (ha : a < (2*D)^r) (hb : b < (2*D)^r) (hc : c < (2*D)^r)
      (eq : a+c=b+b) (ab : C a = C b) (bc : C b = C c) : a = c := by
    have lift {x y : ℕ} (e : C x = C y) : hi x = hi y ∧ norm x = norm y := by
      have f : flag x = flag y := congrArg Prod.fst e
      exact ⟨by funext i; simp only [hi,f],congrArg (fun p => p.2.val) e⟩
    obtain ⟨h1,n1⟩ := lift ab; obtain ⟨h2,n2⟩ := lift bc
    have split x (h : x < (2 * D) ^ r) :
        Behrend.map (2*D) (hi x) + Behrend.map (2*D) (lo x) = x := by
      rw [← map_add, ← decomp]; exact (v_ok x h).2
    have ea := split a ha; have eb := split b hb; have ec := split c hc
    rw [h1] at ea; rw [← h2] at ec
    have same : lo a + lo c = lo b + lo b := by
      apply Behrend.map_injOn (d := 2*D) (fun i => by
        change lo a i + lo c i < _; have := low a i; have := low c i; omega) (fun i => by
        change lo b i + lo b i < _; have := low b i; omega)
      rw [map_add,map_add]; omega
    have member x (e : norm x = norm b) : lo x ∈ Behrend.sphere r D (norm b) :=
      mem_filter.mpr ⟨Behrend.mem_box.mpr (low x),e⟩
    have l := Behrend.threeAPFree_sphere (member a n1) (member b rfl) (member c n2.symm) same
    have l' : lo b = lo c := by rw [l] at same; exact (add_left_cancel same).symm
    rw [l,l'] at ea; omega
  refine ⟨C,ap,?_⟩; intro N x y z bound hx hy hz; constructor
  · rintro ⟨u,v'⟩
    have := ap (4*N-x-2*z) (3*N+y-z) (2*N+x+2*y) (by omega) (by omega) (by omega)
      (by omega) u.symm v'; omega
  · intro eq; constructor <;> congr 1 <;> omega

end MathlibExt.Computability.CommunicationComplexity
