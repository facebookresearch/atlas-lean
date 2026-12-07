/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Find
public import Mathlib.Data.Rat.Defs
public import Mathlib.Logic.Equiv.Fin.Basic

@[expose] public section

set_option autoImplicit false

namespace Cslib.KRWCompositionWanted

/-- Boolean functions on `n` input bits. -/
abbrev BooleanFunction (n : ℕ) := (Fin n → Bool) → Bool

/-- De Morgan formula trees with binary AND/OR gates and literal leaves.
Negations occur at leaves and do not contribute to depth; constants have depth zero. -/
inductive Formula (n : ℕ) where
  | const : Bool → Formula n
  | literal : Fin n → Bool → Formula n
  | and : Formula n → Formula n → Formula n
  | or : Formula n → Formula n → Formula n

def Formula.eval {n : ℕ} : Formula n → BooleanFunction n
  | .const b => fun _ => b
  | .literal i b => fun x => if b then x i else !(x i)
  | .and p q => fun x => p.eval x && q.eval x
  | .or p q => fun x => p.eval x || q.eval x

def Formula.depth {n : ℕ} : Formula n → ℕ
  | .const _ | .literal _ _ => 0
  | .and p q | .or p q => max p.depth q.depth + 1

private def Formula.rename {m n : ℕ} (r : Fin m → Fin n) : Formula m → Formula n
  | .const b => .const b
  | .literal i b => .literal (r i) b
  | .and p q => .and (p.rename r) (q.rename r)
  | .or p q => .or (p.rename r) (q.rename r)

private theorem Formula.eval_rename {m n : ℕ} (r : Fin m → Fin n)
    (p : Formula m) (x : Fin n → Bool) :
    (p.rename r).eval x = p.eval (fun i => x (r i)) := by
  induction p <;> simp_all [Formula.rename, Formula.eval]

theorem exists_formula (n : ℕ) (f : BooleanFunction n) :
    ∃ p : Formula n, p.eval = f := by
  induction n with
  | zero =>
      refine ⟨.const (f Fin.elim0), ?_⟩
      funext x
      have hx : x = Fin.elim0 := funext fun i => Fin.elim0 i
      simp [Formula.eval, hx]
  | succ n ih =>
      obtain ⟨p, hp⟩ := ih (fun x => f (Fin.cons false x))
      obtain ⟨q, hq⟩ := ih (fun x => f (Fin.cons true x))
      refine ⟨.or (.and (.literal 0 false) (p.rename Fin.succ))
        (.and (.literal 0 true) (q.rename Fin.succ)), ?_⟩
      funext x
      simp only [Formula.eval, Formula.eval_rename]
      rw [congrFun hp, congrFun hq]
      have hx : Fin.cons (x 0) (fun i => x i.succ) = x := Fin.cons_self_tail x
      cases h : x 0 <;> simp
      all_goals simpa only [h] using congrArg f hx

/-- The minimum depth among formula trees computing `f`. -/
noncomputable def minimumDepth {n : ℕ} (f : BooleanFunction n) : ℕ := by
  classical
  exact Nat.find (show ∃ d : ℕ, ∃ p : Formula n, p.eval = f ∧ p.depth = d from
    (exists_formula n f).elim fun p hp => ⟨p.depth, p, hp, rfl⟩)

theorem minimumDepth_spec {n : ℕ} (f : BooleanFunction n) :
    ∃ p : Formula n, p.eval = f ∧ p.depth = minimumDepth f := by
  classical
  unfold minimumDepth
  exact Nat.find_spec (p := fun d => ∃ p : Formula n, p.eval = f ∧ p.depth = d) _

theorem minimumDepth_le {n : ℕ} (f : BooleanFunction n) (p : Formula n)
    (hp : p.eval = f) : minimumDepth f ≤ p.depth := by
  classical
  unfold minimumDepth
  exact Nat.find_min' _ ⟨p, hp, rfl⟩

/-- Block composition, with block `i` consisting of the coordinates `(i, j)`. -/
def blockComposition {m n : ℕ} (f : BooleanFunction m) (g : BooleanFunction n) :
    BooleanFunction (m * n) :=
  fun x => f (fun i => g (fun j => x (finProdFinEquiv (i, j))))

/-- The fraction of ordered Boolean-function pairs satisfying the additive depth bound. -/
noncomputable def successFraction (C m n : ℕ) : ℚ := by
  classical
  exact ((Finset.univ.filter fun fg : BooleanFunction m × BooleanFunction n =>
    minimumDepth fg.1 + minimumDepth fg.2 ≤
      minimumDepth (blockComposition fg.1 fg.2) + C).card : ℚ) /
    (Fintype.card (BooleanFunction m × BooleanFunction n) : ℚ)

/-- The Karchmer–Raz–Wigderson composition conjecture for formula depth:
`D(f ◇ g) ≥ D(f) + D(g) - O(1)` for almost all Boolean functions `f, g`.
The additive constant is uniform in both arities and both functions.
Here “almost all” means that the fraction of successful pairs tends to one
as both arities tend to infinity independently: for every positive rational
error, one threshold works for every pair of arities above that threshold.
Depth uses binary de Morgan formula trees, with negations at literal leaves.

Source: James Cook and Ian Mertz, “Tree Evaluation Is in Space
O(log n · log log n)”, STOC 2024, §6.1, Conjecture 1;
doi:10.1145/3618260.3649664; ECCC TR23-174. -/
theorem_wanted krw_composition_depth_wanted :
  ∃ C : ℕ, ∀ ε : ℚ, 0 < ε → ∃ N : ℕ,
    ∀ m n : ℕ, N ≤ m → N ≤ n → 1 - ε ≤ successFraction C m n

end Cslib.KRWCompositionWanted
