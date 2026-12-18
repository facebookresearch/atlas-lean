/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSubsequenceFiniteRoos
meta import Lean.Elab.Tactic.Omega
meta import Mathlib.Tactic.Abel

/-!
# Finite transported intervals for actual subsequence refinements

Pointwise ordered monotone index maps give the original reverse-index natural
transformation. Applying the actual tower supplies its refinement morphism.
Finite interval sums split through the original bonding maps, including
repeated indices and overlapping refinement intervals.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open scoped BigOperators

universe u v

namespace CategoryTheory.Limits.SequentialSubsequence

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasCountableProducts C]

/-- **Actual reverse-index refinement transformation.**
For monotone $r,s:\mathbb N\to\mathbb N$ with $r(n)\le s(n)$, the
transformation $s^{\mathrm{op}}\Rightarrow r^{\mathrm{op}}$ has the original
component $(r(n)\le s(n))^{\mathrm{op}}$ in $\mathbb N^{\mathrm{op}}$.

Source: derived here.
-/
def indexRefinement (r s : ℕ → ℕ) (hr : Monotone r) (hs : Monotone s)
    (h : ∀ n, r n ≤ s n) : hs.functor.op ⟶ hr.functor.op where
  app n := (homOfLE (h n.unop)).op
  naturality _ _ _ := Subsingleton.elim _ _

/-- **Original tower morphism induced by an index refinement.**
For an inverse tower $A:\mathbb N^{\mathrm{op}}\to C$ and $r\le s$ as above,
$\beta_{s,r}:s^*A\Rightarrow r^*A$ is the native right whiskering of the
actual reverse-index transformation with $A$.

Source: derived here.
-/
def towerRefinement (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) :
    hs.functor.op ⋙ A ⟶ hr.functor.op ⋙ A :=
  Functor.whiskerRight (indexRefinement r s hr hs h) A

/-- **Original bonding component of the refinement map.**
For $A,r,s,h$ and $n\in\mathbb N$, the actual component is
$\beta_{s,r,n}=t^A_{r(n),s(n)}:A_{s(n)}\to A_{r(n)}$.

Source: derived here.
-/
@[simp]
theorem towerRefinement_app (A : ℕᵒᵖ ⥤ C) (r s : ℕ → ℕ)
    (hr : Monotone r) (hs : Monotone s) (h : ∀ n, r n ≤ s n) (n : ℕ) :
    (towerRefinement A r s hr hs h).app (op n) = bonding A (r n) (s n) (h n) := rfl

/-- **Postcomposition of an original transported coordinate.**
For $a\le b\le c$ in the tower $A$, $x_{b,c};t_{a,b}=x_{a,c}$.
Both sides retain the same original coordinate $\pi_c:P_A\to A_c$.

Source: derived here.
-/
@[reassoc]
theorem transportedCoordinate_post (A : ℕᵒᵖ ⥤ C) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) :
    transportedCoordinate A b c hbc ≫ bonding A a b hab =
      transportedCoordinate A a c (hab.trans hbc) := by
  change (Pi.π (fun n : ℕ => A.obj (op n)) c ≫ bonding A b c hbc) ≫
      bonding A a b hab = Pi.π (fun n : ℕ => A.obj (op n)) c ≫ bonding A a c _
  rw [Category.assoc, bonding_comp]

/-- **Finite interval sums split through the original bonding map.**
For $A$, $a,p,q\in\mathbb N$ and $S_{a,k}=\sum_{j<k}x_{a,a+j}$,
$S_{a,p+q}=S_{a,p}+S_{a+p,q};t_{a,a+p}$.
This is the native finite range decomposition with actual coordinate transport.

Source: derived here.
-/
theorem intervalSum_add (A : ℕᵒᵖ ⥤ C) (a p q : ℕ) :
    intervalSum A a (p + q) = intervalSum A a p +
      intervalSum A (a + p) q ≫ bonding A a (a + p) (Nat.le_add_right a p) := by
  change (∑ j ∈ Finset.range (p + q),
      transportedCoordinate A a (a + j) (Nat.le_add_right a j)) =
    (∑ j ∈ Finset.range p, transportedCoordinate A a (a + j) (Nat.le_add_right a j)) +
      (∑ j ∈ Finset.range q,
        transportedCoordinate A (a + p) ((a + p) + j) (Nat.le_add_right (a + p) j)) ≫
          bonding A a (a + p) (Nat.le_add_right a p)
  rw [Finset.sum_range_add, Preadditive.sum_comp]
  apply congrArg (fun f =>
    (∑ j ∈ Finset.range p, transportedCoordinate A a (a + j) (Nat.le_add_right a j)) + f)
  apply Finset.sum_congr rfl
  intro j hj
  simpa only [Nat.add_assoc] using
    (transportedCoordinate_post A a (a + p) ((a + p) + j)
      (Nat.le_add_right a p) (Nat.le_add_right (a + p) j)).symm

/-- **Finite interval splitting at an intermediate endpoint.**
For $a\le b\le c$ in the original tower,
$S_{a,c-a}=S_{a,b-a}+S_{b,c-b};t_{a,b}$.
Zero-length intervals are retained when adjacent endpoints coincide.

Source: derived here.
-/
theorem intervalSum_between_split (A : ℕᵒᵖ ⥤ C) (a b c : ℕ)
    (hab : a ≤ b) (hbc : b ≤ c) :
    intervalSum A a (c - a) = intervalSum A a (b - a) +
      intervalSum A b (c - b) ≫ bonding A a b hab := by
  have hb : a + (b - a) = b := by omega
  have hgap : (b - a) + (c - b) = c - a := by omega
  simpa only [hb, hgap] using intervalSum_add A a (b - a) (c - b)

/-- **Four-endpoint identity for an actual refinement homotopy.**
For $a\le b\le d$ and $a\le c\le d$, without an order assumption on $b,c$,
$S_{a,c-a}-S_{b,d-b};t_{a,b}=S_{a,b-a}-S_{c,d-c};t_{a,c}$.
Both decompositions are of the same finite interval ending at $d$.

Source: derived here.
-/
theorem intervalSum_four_endpoint (A : ℕᵒᵖ ⥤ C) (a b c d : ℕ)
    (hab : a ≤ b) (hac : a ≤ c) (hbd : b ≤ d) (hcd : c ≤ d) :
    intervalSum A a (c - a) - intervalSum A b (d - b) ≫ bonding A a b hab =
      intervalSum A a (b - a) - intervalSum A c (d - c) ≫ bonding A a c hac := by
  have hh : intervalSum A a (c - a) +
      intervalSum A c (d - c) ≫ bonding A a c hac =
      intervalSum A a (b - a) +
        intervalSum A b (d - b) ≫ bonding A a b hab :=
    (intervalSum_between_split A a c d hac hcd).symm.trans
      (intervalSum_between_split A a b d hab hbd)
  calc
    intervalSum A a (c - a) - intervalSum A b (d - b) ≫ bonding A a b hab =
        (intervalSum A a (c - a) + intervalSum A c (d - c) ≫ bonding A a c hac) -
          (intervalSum A b (d - b) ≫ bonding A a b hab +
            intervalSum A c (d - c) ≫ bonding A a c hac) := by abel
    _ = (intervalSum A a (b - a) + intervalSum A b (d - b) ≫ bonding A a b hab) -
        (intervalSum A b (d - b) ≫ bonding A a b hab +
          intervalSum A c (d - c) ≫ bonding A a c hac) := by rw [hh]
    _ = intervalSum A a (b - a) -
        intervalSum A c (d - c) ≫ bonding A a c hac := by abel

end CategoryTheory.Limits.SequentialSubsequence
