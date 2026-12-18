/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Find
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceProductLimit
meta import Lean.Elab.Tactic.Omega

/-!
# Actual least-above inverse schedules of monotone cofinal sequences

The intrinsic cofinality condition produces a least-above index. Its original
inequalities give an adjunction on opposite natural-number categories and hence
the native initiality used by actual limit comparisons.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

namespace CategoryTheory.Limits.SequentialSubsequence

/-- **Least index whose original selected stage is above a given stage.**
For $r:\mathbb N\to\mathbb N$ and $h_c:\forall n\,\exists k,\ n\le r(k)$,
define $\nu(n)=\min\{k\mid n\le r(k)\}$ using the native least witness.

Source: derived here.
-/
def leastCofinalIndex (r : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ r k) (n : ℕ) : ℕ :=
  Nat.find (hc n)

/-- **The least-above schedule satisfies its original index bound.**
With $r,h_c,\nu$ as above, $n\le r(\nu(n))$ for every $n\in\mathbb N$.

Source: derived here.
-/
theorem leastCofinalIndex_spec (r : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ r k) (n : ℕ) :
    n ≤ r (leastCofinalIndex r hc n) :=
  Nat.find_spec (hc n)

/-- **Leastness compares the inverse schedule with any admissible index.**
For $n,k\in\mathbb N$, the original inequality $n\le r(k)$ implies
$\nu(n)\le k$.

Source: derived here.
-/
theorem leastCofinalIndex_min (r : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ r k)
    (n k : ℕ) (h : n ≤ r k) : leastCofinalIndex r hc n ≤ k :=
  Nat.find_min' (hc n) h

/-- **The least-above inverse schedule is monotone.**
The inclusions of the sets $\{k\mid m\le r(k)\}\subseteq\{k\mid n\le r(k)\}$
for $n\le m$ imply $\nu(n)\le\nu(m)$; this needs no monotonicity of $r$.

Source: derived here.
-/
theorem leastCofinalIndex_monotone (r : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ r k) :
    Monotone (leastCofinalIndex r hc) := by
  intro n m hnm
  exact leastCofinalIndex_min r hc n _ (hnm.trans (leastCofinalIndex_spec r hc m))

/-- **The inverse schedule stays below the original selected index.**
For every $n$, the admissible index $n$ gives $\nu(r(n))\le n$.

Source: derived here.
-/
theorem leastCofinalIndex_selected_le (r : ℕ → ℕ) (hc : ∀ n, ∃ k, n ≤ r k)
    (n : ℕ) : leastCofinalIndex r hc (r n) ≤ n :=
  leastCofinalIndex_min r hc (r n) n le_rfl

/-- **Selected stages are recovered as original integer indices.**
If $r$ is monotone, the two intrinsic inequalities imply
$r(\nu(r(n)))=r(n)$, including repeated values of $r$.

Source: derived here.
-/
theorem leastCofinalIndex_selected (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (n : ℕ) :
    r (leastCofinalIndex r hc (r n)) = r n := by
  exact le_antisymm (hr (leastCofinalIndex_selected_le r hc n))
    (leastCofinalIndex_spec r hc (r n))

/-- **Least-above indices form the original order adjunction.**
For monotone $r$ and all $n,k\in\mathbb N$,
$\nu(n)\le k\iff n\le r(k)$.

Source: derived here.
-/
theorem leastCofinalIndex_le_iff (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) (n k : ℕ) :
    leastCofinalIndex r hc n ≤ k ↔ n ≤ r k := by
  constructor
  · intro h
    exact (leastCofinalIndex_spec r hc n).trans (hr h)
  · exact leastCofinalIndex_min r hc n k

/-- **The least-above schedule is itself cofinal.**
For monotone cofinal $r$, the stage $r(n)+1$ satisfies
$n<\nu(r(n)+1)$, so every $n$ lies below some value of $\nu$.

Source: derived here.
-/
theorem leastCofinalIndex_cofinal (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) : ∀ n, ∃ k, n ≤ leastCofinalIndex r hc k := by
  intro n
  refine ⟨r n + 1, ?_⟩
  by_contra h
  have hν : leastCofinalIndex r hc (r n + 1) ≤ n := by omega
  have ht := (leastCofinalIndex_spec r hc (r n + 1)).trans (hr hν)
  omega

/-- **Actual opposite-index adjunction for a cofinal schedule.**
For monotone cofinal $r$, the order equivalence
$\nu(m)\le n\iff m\le r(n)$ gives $r^{\mathrm{op}}\dashv\nu^{\mathrm{op}}$.
Both functors and all morphisms are the native preorder-category ones.

Source: derived here.
-/
def cofinalIndexAdjunction (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) :
    hr.functor.op ⊣ (leastCofinalIndex_monotone r hc).functor.op :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun n m =>
        { toFun := fun f =>
            (homOfLE ((leastCofinalIndex_le_iff r hr hc m.unop n.unop).2
              (leOfHom f.unop))).op
          invFun := fun f =>
            (homOfLE ((leastCofinalIndex_le_iff r hr hc m.unop n.unop).1
              (leOfHom f.unop))).op
          left_inv := fun _ => Subsingleton.elim _ _
          right_inv := fun _ => Subsingleton.elim _ _ }
      homEquiv_naturality_left_symm := by intros; apply Subsingleton.elim
      homEquiv_naturality_right := by intros; apply Subsingleton.elim }

/-- **Initiality is earned from the original cofinal index condition.**
For monotone cofinal $r$, the actual functor $r^{\mathrm{op}}$ is initial by
its constructed native adjunction; no initiality or isomorphism is assumed.

Source: derived here.
-/
theorem cofinalIndex_initial (r : ℕ → ℕ) (hr : Monotone r)
    (hc : ∀ n, ∃ k, n ≤ r k) : hr.functor.op.Initial :=
  Functor.initial_of_adjunction (cofinalIndexAdjunction r hr hc)

end CategoryTheory.Limits.SequentialSubsequence
