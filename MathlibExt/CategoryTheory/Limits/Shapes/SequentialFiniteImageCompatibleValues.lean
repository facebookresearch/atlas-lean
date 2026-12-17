/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Limits
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Compatible values from explicit stabilization of original finite images

Let $F:\mathbb N^{\mathrm{op}}\to\mathrm{Type}$ be the given native diagram,
with nonempty objects. Give actual stages $N(r)\ge r$ such that the image of
$F_s\to F_r$ is unchanged for every $s\ge N(r)$. This is an explicit finite-image
stabilization schedule, not a compatible-family or limit-surjectivity premise.

The stable image in $F_r$ is the image from stage $N(r)$. For two adjacent stages,
choose a common deeper stage: stabilization identifies both stable images with
its images. The original map between the stable images is therefore surjective.
Starting at any stable value in degree zero, natural-number recursion chooses
compatible stable values in all original objects.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace CategoryTheory.Limits

/-- **Explicit stable finite images provide compatible original values.** Let
$F:\mathbb N^{\mathrm{op}}\to\mathrm{Type}_u$ have nonempty objects. Suppose an
actual schedule $N(r)\ge r$ satisfies
$\operatorname{im}(F_s\to F_r)=\operatorname{im}(F_{N(r)}\to F_r)$ for every
$s\ge N(r)$. Then there are original values $x_r\in F_r$ with
$F(r+1\to r)x_{r+1}=x_r$ for every $r$.

Source: derived here. -/
lemma sequentialCompatibleValues_of_finiteImageStabilization
    (F : OrderDual ℕ ⥤ Type u) (N : ℕ → ℕ) (hN : ∀ r, r ≤ N r)
    (hne : ∀ r : ℕ, Nonempty (F.obj (r : OrderDual ℕ)))
    (hstable : ∀ r s : ℕ, ∀ hs : N r ≤ s,
      Set.range (F.map (homOfLE (le_trans (hN r) hs) :
        (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ))) =
      Set.range (F.map (homOfLE (hN r) :
        (N r : OrderDual ℕ) ⟶ (r : OrderDual ℕ)))) :
    ∃ x : ∀ r : ℕ, F.obj (r : OrderDual ℕ), ∀ r,
      F.map (homOfLE (Nat.le_succ r) :
        (r + 1 : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) (x (r + 1)) = x r := by
  classical
  have hcomp (r s t : ℕ) (hsr : s ≤ r) (hts : t ≤ s)
      (x : F.obj (r : OrderDual ℕ)) :
      F.map (homOfLE hts : (s : OrderDual ℕ) ⟶ (t : OrderDual ℕ))
          (F.map (homOfLE hsr : (r : OrderDual ℕ) ⟶ (s : OrderDual ℕ)) x) =
        F.map (homOfLE (le_trans hts hsr) :
          (r : OrderDual ℕ) ⟶ (t : OrderDual ℕ)) x := by
    let a : (r : OrderDual ℕ) ⟶ (s : OrderDual ℕ) := homOfLE hsr
    let b : (s : OrderDual ℕ) ⟶ (t : OrderDual ℕ) := homOfLE hts
    let c : (r : OrderDual ℕ) ⟶ (t : OrderDual ℕ) := homOfLE (le_trans hts hsr)
    have hc : a ≫ b = c := Subsingleton.elim _ _
    have h := congrArg
      (fun f : F.obj (r : OrderDual ℕ) ⟶ F.obj (t : OrderDual ℕ) => f x)
      (F.map_comp a b)
    change F.map (a ≫ b) x = F.map b (F.map a x) at h
    exact h.symm.trans (congrArg (fun f => F.map f x) hc)
  let E (r : ℕ) : Set (F.obj (r : OrderDual ℕ)) :=
    Set.range (F.map (homOfLE (hN r) : (N r : OrderDual ℕ) ⟶ (r : OrderDual ℕ)))
  have hE (r s : ℕ) (hs : N r ≤ s) : E r =
      Set.range (F.map (homOfLE (le_trans (hN r) hs) :
        (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ))) := (hstable r s hs).symm
  have hmap (r : ℕ) (x : E (r + 1)) :
      F.map (homOfLE (Nat.le_succ r) :
        (r + 1 : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) x.val ∈ E r := by
    let s := max (N r) (N (r + 1))
    have hs0 : N r ≤ s := le_max_left _ _
    have hs1 : N (r + 1) ≤ s := le_max_right _ _
    have hr1 : r + 1 ≤ s := le_trans (hN (r + 1)) hs1
    obtain ⟨z, hz⟩ : ∃ z : F.obj (s : OrderDual ℕ),
        F.map (homOfLE hr1 : (s : OrderDual ℕ) ⟶ (r + 1 : OrderDual ℕ)) z = x.val := by
      have hx := x.property
      rw [hE (r + 1) s hs1] at hx
      exact hx
    have hz0 : F.map (homOfLE (le_trans (hN r) hs0) :
        (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) z ∈ E r := by
      rw [hE r s hs0]
      exact ⟨z, rfl⟩
    rw [← hz, hcomp s (r + 1) r hr1 (Nat.le_succ r)]
    exact hz0
  let bond (r : ℕ) : E (r + 1) → E r := fun x =>
    ⟨F.map (homOfLE (Nat.le_succ r) :
      (r + 1 : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) x.val, hmap r x⟩
  have hsurj (r : ℕ) : Function.Surjective (bond r) := by
    intro y
    let s := max (N r) (N (r + 1))
    have hs0 : N r ≤ s := le_max_left _ _
    have hs1 : N (r + 1) ≤ s := le_max_right _ _
    have hr1 : r + 1 ≤ s := le_trans (hN (r + 1)) hs1
    obtain ⟨z, hz⟩ : ∃ z : F.obj (s : OrderDual ℕ),
        F.map (homOfLE (le_trans (hN r) hs0) :
          (s : OrderDual ℕ) ⟶ (r : OrderDual ℕ)) z = y.val := by
      have hy := y.property
      rw [hE r s hs0] at hy
      exact hy
    have hm : F.map (homOfLE hr1 :
        (s : OrderDual ℕ) ⟶ (r + 1 : OrderDual ℕ)) z ∈ E (r + 1) := by
      rw [hE (r + 1) s hs1]
      exact ⟨z, rfl⟩
    refine ⟨⟨_, hm⟩, ?_⟩
    apply Subtype.ext
    change F.map (homOfLE (Nat.le_succ r) :
      (r + 1 : OrderDual ℕ) ⟶ (r : OrderDual ℕ))
      (F.map (homOfLE hr1 : (s : OrderDual ℕ) ⟶ (r + 1 : OrderDual ℕ)) z) = y.val
    rw [hcomp s (r + 1) r hr1 (Nat.le_succ r), hz]
  let a := Classical.choice (hne (N 0))
  let start : E 0 := ⟨F.map (homOfLE (hN 0) :
    (N 0 : OrderDual ℕ) ⟶ (0 : OrderDual ℕ)) a, ⟨a, rfl⟩⟩
  let next (r : ℕ) (x : E r) : E (r + 1) := Classical.choose (hsurj r x)
  let x : ∀ r, E r := Nat.rec start (fun r xr => next r xr)
  refine ⟨fun r => (x r).val, ?_⟩
  intro r
  have h := congrArg Subtype.val (Classical.choose_spec (hsurj r (x r)))
  exact h

end CategoryTheory.Limits
