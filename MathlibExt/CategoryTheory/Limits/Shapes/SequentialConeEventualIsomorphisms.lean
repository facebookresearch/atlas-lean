/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Limits.IsLimit
public import Mathlib.CategoryTheory.Limits.HasLimits
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# A native sequential cone is limiting when its actual structure maps eventually invert

Let $X:\mathbb N^{\mathrm{op}}\to C$ be the original diagram and $q$ an
actual cone with point $T$. If its structure map $q_r:T\to X_r$ is invertible
for every $r\ge B$, every cone maps uniquely to $T$ via its actual degree-$B$
component followed by $q_B^{-1}$.

At an arbitrary earlier stage $r$, the common stage $\max(r,B)$ and the
original two cone equations prove the required factorization. Thus the original
cone is limiting and its canonical map to the native limit is an isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]
  {X : OrderDual ℕ ⥤ C} (q : Cone X) (B : ℕ)
  (hq : ∀ r : ℕ, B ≤ r → IsIso (q.π.app (r : OrderDual ℕ)))

/-- **Eventually invertible original cone maps give the native limit property.**

Let C be a category, X:N^op->C the given diagram, and q its actual cone with point T. Write
q_r:T->X_r for its structure maps. Fix B in N and assume IsIso(q_r) whenever B<=r; no existence
of a separate limit is required.

For the original $X,q,T,B$ above, suppose each actual $q_r:T\to X_r$ is
invertible whenever $B\le r$. Then $q$ is a limit cone. For any other cone
$t$, its unique map to $T$ is $q_B^{-1}\circ t_B$; earlier stages use the
original cone maps through ${\max(r,B)}$.

Source: derived here. -/
def originalSequentialCone_isLimit_of_eventually_isIso : IsLimit q := by
  letI : IsIso (q.π.app (B : OrderDual ℕ)) := hq B le_rfl
  refine
    { lift := fun t => t.π.app (B : OrderDual ℕ) ≫ inv (q.π.app (B : OrderDual ℕ))
      fac := ?_
      uniq := ?_ }
  · intro t r
    let k := max (r : ℕ) B
    let fB : (k : OrderDual ℕ) ⟶ (B : OrderDual ℕ) := homOfLE (le_max_right (r : ℕ) B)
    let fr : (k : OrderDual ℕ) ⟶ r := homOfLE (le_max_left (r : ℕ) B)
    letI : IsIso (q.π.app (k : OrderDual ℕ)) := hq k (le_max_right (r : ℕ) B)
    have hB : X.map fB =
        inv (q.π.app (k : OrderDual ℕ)) ≫ q.π.app (B : OrderDual ℕ) := by
      rw [← q.w fB, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    have hr : X.map fr = inv (q.π.app (k : OrderDual ℕ)) ≫ q.π.app r := by
      rw [← q.w fr, ← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
    have hBr : X.map fB ≫ inv (q.π.app (B : OrderDual ℕ)) ≫ q.π.app r = X.map fr := by
      calc
        X.map fB ≫ inv (q.π.app (B : OrderDual ℕ)) ≫ q.π.app r =
            (inv (q.π.app (k : OrderDual ℕ)) ≫ q.π.app (B : OrderDual ℕ)) ≫
              (inv (q.π.app (B : OrderDual ℕ)) ≫ q.π.app r) := by rw [hB]
        _ = (inv (q.π.app (k : OrderDual ℕ)) ≫
            (q.π.app (B : OrderDual ℕ) ≫ inv (q.π.app (B : OrderDual ℕ)))) ≫
              q.π.app r := by simp only [Category.assoc]
        _ = inv (q.π.app (k : OrderDual ℕ)) ≫ q.π.app r := by
          rw [IsIso.hom_inv_id, Category.comp_id]
        _ = X.map fr := hr.symm
    calc
      (t.π.app (B : OrderDual ℕ) ≫ inv (q.π.app (B : OrderDual ℕ))) ≫ q.π.app r =
          ((t.π.app (k : OrderDual ℕ) ≫ X.map fB) ≫
            inv (q.π.app (B : OrderDual ℕ))) ≫ q.π.app r := by rw [t.w fB]
      _ = t.π.app (k : OrderDual ℕ) ≫
          (X.map fB ≫ inv (q.π.app (B : OrderDual ℕ)) ≫ q.π.app r) := by
        simp only [Category.assoc]
      _ = t.π.app (k : OrderDual ℕ) ≫ X.map fr := congrArg (fun f => _ ≫ f) hBr
      _ = t.π.app r := t.w fr
  · intro t m hm
    change m = t.π.app (B : OrderDual ℕ) ≫ inv (q.π.app (B : OrderDual ℕ))
    rw [← hm (B : OrderDual ℕ), Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- **The original eventually invertible cone has an invertible native limit map.**

Let C be a category, X:N^op->C the given diagram with a native limit, and q its actual cone with
point T and maps q_r:T->X_r. Fix B in N and assume IsIso(q_r) for every r>=B. The native limit
lift is the map determined by this given cone.

If the original $X$ has a native limit, the canonical map
$T\to\lim X$ induced by the same cone $q$ is an isomorphism. Its limit
property is earned from the actual structure maps $q_r$ for $r\ge B$.

Source: derived here. -/
lemma originalSequentialCone_limitLift_isIso_of_eventually_isIso [HasLimit X] :
    IsIso (limit.lift X q) :=
  (IsLimit.nonempty_isLimit_iff_isIso_lift (limit.isLimit X)).1
    ⟨originalSequentialCone_isLimit_of_eventually_isIso q B hq⟩

end CategoryTheory.Limits
