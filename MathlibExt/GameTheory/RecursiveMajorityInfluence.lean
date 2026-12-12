/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Influence of a leaf in recursive majority

At height $h$, an input assigns one bit to each of the $3^h$ leaves. Under the uniform
distribution on this entire Boolean cube, every fixed leaf is pivotal with probability $2^{-h}$.
-/

@[expose] public section

namespace MathlibExt.GameTheory.RecursiveMajority

open BooleanCube Finset
open scoped BigOperators

/-- **Labels of a child subtree.** In an assignment with $3n$ leaves, the $k$th label in
child $j$ is the label with index $3k+j$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, Example 9.1.3, p. 172 (complete ternary tree). The
interleaved leaf indexing is defined here. -/
def block {n : ℕ} (x : BoolCube (n * 3)) (j : Fin 3) : BoolCube n :=
  fun k => x (finProdFinEquiv (k, j))

/-- **Root of a complete ternary majority tree.** At height $0$ the root is the only leaf;
otherwise it takes the majority of its three child roots. The leaves under child $j$ are
those with indices $3k+j$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, Example 9.1.3, p. 172, the recursive majority rule. -/
def root : (h : ℕ) → BoolCube (3 ^ h) → Bool
  | 0, x => x 0
  | h + 1, x => Bool.atLeastTwo (root h (block x 0)) (root h (block x 1)) (root h (block x 2))

private theorem root_not (h : ℕ) (x : BoolCube (3 ^ h)) :
    root h (fun i => !(x i)) = !(root h x) := by
  induction h with
  | zero => rfl
  | succ h ih =>
    have hn (j : Fin 3) : root h (block (fun i => !(x i)) j) = !(root h (block x j)) :=
      ih (block x j)
    simp only [root]
    erw [hn 0, hn 1, hn 2]
    exact (show ∀ a b c : Bool, Bool.atLeastTwo (!a) (!b) (!c) = !(Bool.atLeastTwo a b c) by
      decide) _ _ _

private def diff (a b : Bool) : ℝ := if a ≠ b then 1 else 0

private lemma fair (h : ℕ) (b : Bool) : (𝔼 x, diff b (root h x)) = 1 / 2 := by
  let neg (x : BoolCube (3 ^ h)) : BoolCube (3 ^ h) := fun i => !(x i)
  have hi : Function.Involutive neg := fun x => by funext i; simp [neg]
  have eqAvg : (𝔼 x, diff b (!(root h x))) = 𝔼 x, diff b (root h x) :=
    Fintype.expect_bijective neg hi.bijective _ _ fun x => by rw [← root_not]
  have hpair (c : Bool) : diff b c + diff b (!c) = 1 := by cases b <;> cases c <;> norm_num [diff]
  have hs := expect_add_distrib univ (fun x => diff b (root h x)) (fun x => diff b (!(root h x)))
  simp only [hpair, Fintype.expect_const, eqAvg] at hs
  linarith

private def splitCube (n : ℕ) : BoolCube (n * 3) ≃ (Fin 3 → BoolCube n) where
  toFun := block
  invFun t i := t (finProdFinEquiv.symm i).2 (finProdFinEquiv.symm i).1
  left_inv x := funext fun i => congrArg x (finProdFinEquiv.apply_symm_apply i)
  right_inv t := by funext j k; simp [block]

private def triple (α : Type*) : (Fin 3 → α) ≃ α × α × α where
  toFun t := (t 0, t 1, t 2)
  invFun t := ![t.1, t.2.1, t.2.2]
  left_inv t := by funext j; fin_cases j <;> rfl
  right_inv _ := rfl

private lemma expect_pair {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    (𝔼 t, f t) = 𝔼 a, 𝔼 b, f (a, b) := by
  simpa only [univ_product_univ] using expect_product univ univ f

private lemma expect_blocks {n : ℕ} (σ : Equiv.Perm (Fin 3))
    (f : BoolCube n → BoolCube n → BoolCube n → ℝ) :
    (𝔼 x, f (block x (σ 0)) (block x (σ 1)) (block x (σ 2))) = 𝔼 a, 𝔼 b, 𝔼 c, f a b c := by
  let e := (splitCube n).trans ((σ.symm.arrowCongr (Equiv.refl _)).trans (triple _))
  calc
    _ = 𝔼 t : BoolCube n × BoolCube n × BoolCube n, f t.1 t.2.1 t.2.2 :=
      Fintype.expect_equiv e _ _ fun _ => rfl
    _ = _ := by rw [expect_pair]; simp_rw [expect_pair (fun t : _ × _ => f _ t.1 t.2)]

private lemma block_flip {n : ℕ} (x : BoolCube (n * 3)) (k : Fin n) (b c : Fin 3) :
    block (flipCoord x (finProdFinEquiv (k, b))) c =
      if c = b then flipCoord (block x c) k else block x c := by
  funext l
  by_cases hc : c = b <;> by_cases hl : l = k <;>
    simp [block, flipCoord, Function.update, hc, hl]

private lemma root_swap (h : ℕ) (x : BoolCube (3 ^ (h + 1))) (b : Fin 3) :
    root (h + 1) x = Bool.atLeastTwo (root h (block x (Equiv.swap 0 b 0)))
      (root h (block x (Equiv.swap 0 b 1))) (root h (block x (Equiv.swap 0 b 2))) := by
  have hs (t : Fin 3 → Bool) (j : Fin 3) : Bool.atLeastTwo (t 0) (t 1) (t 2) =
      Bool.atLeastTwo (t (Equiv.swap 0 j 0)) (t (Equiv.swap 0 j 1)) (t (Equiv.swap 0 j 2)) := by
    decide +revert
  exact hs (fun j => root h (block x j)) b

private lemma pivot_step (h : ℕ) (x : BoolCube (3 ^ (h + 1))) (k : Fin (3 ^ h)) (b : Fin 3) :
    let σ := Equiv.swap 0 b
    diff (root (h + 1) x) (root (h + 1) (flipCoord x (finProdFinEquiv (k, b)))) =
      diff (root h (block x (σ 0))) (root h (flipCoord (block x (σ 0)) k)) *
        diff (root h (block x (σ 1))) (root h (block x (σ 2))) := by
  dsimp only
  have hne (c : Fin 3) (hc : c ≠ 0) : Equiv.swap 0 b c ≠ b := by
    simpa using (Equiv.swap 0 b).injective.ne hc
  rw [root_swap h x b, root_swap h (flipCoord x (finProdFinEquiv (k, b))) b]
  simp only [Equiv.swap_apply_left]
  erw [block_flip x k b b, block_flip x k b (Equiv.swap 0 b 1),
    block_flip x k b (Equiv.swap 0 b 2)]
  simp only [ite_eq_right (hne 1 (by decide)), ite_eq_right (hne 2 (by decide))]
  suffices ∀ a a' b c : Bool, diff (Bool.atLeastTwo a b c) (Bool.atLeastTwo a' b c) =
      diff a a' * diff b c from this ..
  intro a a' b c
  cases a <;> cases a' <;> cases b <;> cases c <;> norm_num [diff, Bool.atLeastTwo]

/-- **Pivotal probability of any fixed leaf.** Assign independent fair bits to the $3^h$ leaves
of a complete ternary tree of height $h$. Flipping any specified leaf $i$ changes the recursive
majority at the root with probability $(1/2)^h$. The average is over all leaf assignments.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §9.3.1, pp. 175–176, the leaf influence calculation
for Example 9.1.3. -/
theorem pivotal_probability (h : ℕ) (i : Fin (3 ^ h)) :
    (𝔼 x, if root h x ≠ root h (flipCoord x i) then (1 : ℝ) else 0) = (1 / 2 : ℝ) ^ h := by
  change (𝔼 x, diff (root h x) (root h (flipCoord x i))) = _
  induction h with
  | zero =>
    have : i = 0 := @Subsingleton.elim (Fin 1) _ _ _
    subst i
    simp [root, diff]
  | succ h ih =>
    obtain ⟨⟨k, b⟩, rfl⟩ := (finProdFinEquiv (m := 3 ^ h) (n := 3)).surjective i
    let σ := Equiv.swap 0 b
    calc
      _ = 𝔼 x : BoolCube (3 ^ h * 3),
          diff (root h (block x (σ 0))) (root h (flipCoord (block x (σ 0)) k)) *
            diff (root h (block x (σ 1))) (root h (block x (σ 2))) :=
        expect_congr rfl fun x _ => pivot_step h x k b
      _ = 𝔼 x, 𝔼 y, 𝔼 z, diff (root h x) (root h (flipCoord x k)) * diff (root h y) (root h z) :=
        expect_blocks σ (fun x y z =>
          diff (root h x) (root h (flipCoord x k)) * diff (root h y) (root h z))
      _ = _ := by
        simp_rw [← Finset.mul_expect, fair, Fintype.expect_const]
        rw [← Finset.expect_mul, ih, pow_succ]

/-- **Boolean-cube influence of recursive majority.** For the sign-valued root function on
$3^h$ independent fair bits, each coordinate $i$ has influence $(1/2)^h$.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §9.3.1, pp. 175–176, the individual leaf influence
for Example 9.1.3 in the sign convention. -/
theorem boolInfluence_root (h : ℕ) (i : Fin (3 ^ h)) :
    boolInfluence (fun x => cubeVal (root h x)) i = (1 / 2 : ℝ) ^ h := by
  rw [← pivotal_probability h i]
  apply expect_congr rfl
  intro x _
  change ((cubeVal (root h x) - cubeVal (root h (flipCoord x i))) / 2) ^ 2 = _
  cases root h x <;> cases root h (flipCoord x i) <;> norm_num [cubeVal]

end MathlibExt.GameTheory.RecursiveMajority
