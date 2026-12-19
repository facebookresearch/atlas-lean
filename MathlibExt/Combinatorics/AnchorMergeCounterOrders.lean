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
# Three coincidence counters on anchored bucket merges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan describes static hashing into buckets. The three
calibrated merge counts and identification from three distinct leaves are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.AnchorMergeCounterOrders

/-- **Scaled increases of the pair, triple and quartet collision counters.**
Merge an anchor of load $h$ and a leaf of load $x$. The counters count unordered
subsets which previously met both buckets. Fixed arity factors $2$ and $12$ are
absorbed into positive reporting gains, independent of the chosen leaf.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan considers colliding static addresses. The three
merged-bucket readouts are defined here. -/
def counters (h x a b c : ℝ) := (a*h*x,b*h*x*(h+x-2),
  c*h*x*(2*x^2+3*h*x+2*h^2-9*x-9*h+11))

/-- **Three distinct leaves calibrate a star of bucket merges with unknown gains.**
Each experiment merges the same positive anchor with one positive leaf. Suppose
three of the named leaf loads are pairwise distinct. Pair, triple and quartet gains
are all positive but are not tied across counters. Agreement for every named leaf
identifies both anchors, all leaves and all gains. The algebra extends from integer
occupancies to positive real arguments of the falling-factorial formulas.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.5.3, static bucket hashing, p. 67. Vadhan uses static bucket collisions. The three-arity
identification of both load scales and all reporting gains in an anchored merge experiment is
derived here. -/
theorem identify {I : Type*} (i j k : I) (x y : I → ℝ) (h H a b c A B C : ℝ)
    (pos : 0 < h ∧ 0 < a ∧ 0 < b ∧ 0 < c) (alt : 0 < H ∧ 0 < A ∧ 0 < B ∧ 0 < C)
    (px : ∀ l, 0 < x l) (ij : x i ≠ x j) (jk : x j ≠ x k) (ik : x i ≠ x k) :
    (∀ l,counters h (x l) a b c=counters H (y l) A B C) ↔
      h=H ∧ x=y ∧ a=A ∧ b=B ∧ c=C := by
  obtain ⟨ph,pa,pb,pc⟩ := pos; obtain ⟨pH,pA,pB,pC⟩ := alt
  constructor
  · intro obs; let t := a*h/(A*H)
    have pt : 0<t := by dsimp [t]; positivity
    have compat l : t*x l=y l := by
      have e := congrArg Prod.fst (obs l); change a*h*x l=A*H*y l at e
      dsimp [t]; field_simp; linear_combination e
    let v := b*h; let V := B*H*t; let w := c*h; let W := C*H*t
    have tri l : v*(h+x l-2)=V*(H+t*x l-2) := by
      have e := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (obs l); rw [←compat l] at e
      apply mul_right_cancel₀ (px l).ne'; dsimp [counters,v,V] at *; linear_combination e
    let f := fun (h x : ℝ) ↦ 2*x^2+3*h*x+2*h^2-9*x-9*h+11
    have four l : w*f h (x l)=W*f H (t*x l) := by
      have e := congrArg (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (obs l); rw [←compat l] at e
      apply mul_right_cancel₀ (px l).ne'; dsimp [counters,w,W,f] at *; linear_combination e
    have sv : v=V*t := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ij); linear_combination tri i-tri j
    have pv : V≠0 := by dsimp [V]; positivity
    have v0 : t*(h-2)=H-2 := by
      apply mul_left_cancel₀ pv; linear_combination tri i-(h+x i-2)*sv
    let u := 2*(w-W*t^2); let v' := (3*h-9)*w-(3*H-9)*W*t
    have sec l m (ne : x l≠x m) : u*(x l+x m)+v'=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ne); dsimp [u,v',f] at *
      linear_combination four l-four m
    have z : u=0 := by
      apply mul_right_cancel₀ (sub_ne_zero.mpr ik); linear_combination sec i j ij-sec j k jk
    have wz : w=W*t^2 := by dsimp only [u] at z; linarith
    have affine : (3*h-9)*t=3*H-9 := by
      apply mul_right_cancel₀ (show W*t≠0 by dsimp [W]; positivity)
      have s := sec i j ij; rw [z,zero_mul,zero_add] at s; dsimp only [v'] at s
      linear_combination s-(3*h-9)*wz
    have one : t=1 := by linarith only [affine,v0]
    rw [one] at v0; have anchor : h=H := by linarith
    subst H
    have words : x=y := funext (fun l ↦ by simpa [one] using compat l)
    subst y; have e := congrArg Prod.fst (obs i); change a*h*x i=A*h*x i at e
    have aa := mul_right_cancel₀ ph.ne' (mul_right_cancel₀ (px i).ne' e)
    dsimp only [v,V] at sv; dsimp only [w,W] at wz; rw [one] at sv wz
    exact ⟨rfl,rfl,aa,mul_right_cancel₀ ph.ne' (by simpa using sv),
      mul_right_cancel₀ ph.ne' (by simpa using wz)⟩
  · rintro ⟨rfl,rfl,rfl,rfl,rfl⟩ l; rfl

end MathlibExt.Combinatorics.AnchorMergeCounterOrders
