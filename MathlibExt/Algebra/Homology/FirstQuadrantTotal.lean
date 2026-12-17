/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua

module

public import MathlibExt.Algebra.Homology.TotalComplexDownNat
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

public meta import Lean.Elab.Tactic.Omega

/-!
# Finite antidiagonal presentations of first-quadrant totals

For a nonnegative homological bicomplex, total degree n consists of
the bidegrees (p,q) with p+q=n. They are canonically indexed by
p∈Fin(n+1), with q=n−p.

In a preadditive category with finite coproducts,
these finite antidiagonals define the total complex and give
Tot(K)_n ≅ ⨁_(p=0)^n K_(p,n−p).
The object and morphism worlds of the target category are independent.
-/

@[expose] public section

open CategoryTheory Limits

noncomputable section

universe v u

namespace HomologicalComplex₂

local notation "NatTotalFiber" =>
  TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)

/-- The native total-degree fiber in the original bidegree spelling. -/
abbrev DownNatTotalFiber (n : ℕ) :=
  TotalFiber (ComplexShape.down ℕ) (ComplexShape.down ℕ) (ComplexShape.down ℕ) n

@[simp]
theorem downNatTotalFiber_mem (n : ℕ) (x : NatTotalFiber n) :
    x.val.1 + x.val.2 = n :=
  x.property

/-- For a pair (p,q) of nonnegative integers with p+q=n,
the horizontal coordinate p belongs to Fin(n+1), since p≤n.
This defines the map from the total-degree fiber to Fin(n+1). -/
def downNatTotalFiberToFin (n : ℕ) : NatTotalFiber n → Fin (n + 1) :=
  fun x => ⟨x.val.1, by
    have hx := x.property
    change x.val.1 + x.val.2 = n at hx
    omega⟩

/-- For p∈Fin(n+1), the pair (p,n−p) belongs to the
nonnegative total-degree fiber at n.
The subtraction is justified by p≤n and recovers its unique
vertical coordinate. -/
def finToDownNatTotalFiber (n : ℕ) : Fin (n + 1) → NatTotalFiber n :=
  fun p => ⟨(p.val, n - p.val), by
    change p.val + (n - p.val) = n
    omega⟩

/-- For n∈ℕ, the antidiagonal pairs (p,q) with p+q=n are
equivalent to Fin(n+1). The forward map takes p, and the inverse
sends p to (p,n−p). -/
def downNatTotalFiberEquivFin (n : ℕ) :
    NatTotalFiber n ≃ Fin (n + 1) where
  toFun := downNatTotalFiberToFin n
  invFun := finToDownNatTotalFiber n
  left_inv x := by
    apply Subtype.ext
    apply Prod.ext
    · rfl
    · have hx := x.property
      change x.val.1 + x.val.2 = n at hx
      dsimp [finToDownNatTotalFiber, downNatTotalFiberToFin]
      omega
  right_inv _ := rfl

theorem downNatTotalFiberToFin_injective (n : ℕ) :
    Function.Injective (downNatTotalFiberToFin n) := by
  rintro ⟨⟨xp, xq⟩, hx⟩ ⟨⟨yp, yq⟩, hy⟩ hxy
  change xp + xq = n at hx
  change yp + yq = n at hy
  dsimp [downNatTotalFiberToFin] at hxy
  have hp : xp = yp := congrArg Fin.val hxy
  subst yp
  apply Subtype.ext
  apply Prod.ext
  · rfl
  · exact Nat.add_left_cancel (hx.trans hy.symm)

theorem downNatTotalFiber_finite (n : ℕ) :
    Finite (DownNatTotalFiber n) :=
  inferInstance

/-- Bidegrees in total degree `n` whose horizontal coordinate is at most
`k`. -/
abbrev DownNatHorizontalFilteredFiber (n k : ℕ) :=
  {pq : DownNatTotalFiber n // pq.val.1 ≤ k}

instance downNatHorizontalFilteredFiber_finite (n k : ℕ) :
    Finite (DownNatHorizontalFilteredFiber n k) :=
  inferInstance

/-- Every bidegree in total degree `n` has horizontal coordinate at most
`n`. -/
theorem downNatTotalFiber_fst_le (n : ℕ) (pq : DownNatTotalFiber n) :
    pq.val.1 ≤ n := by
  have hpq := pq.property
  change pq.val.1 + pq.val.2 = n at hpq
  omega

/-- The horizontal filtration is exhaustive in total degree `n` by stage
`n` (and hence by every later stage). -/
def downNatHorizontalFilteredFiberEquiv (n k : ℕ) (h : n ≤ k) :
    DownNatHorizontalFilteredFiber n k ≃ DownNatTotalFiber n where
  toFun pq := pq.1
  invFun pq := ⟨pq, (downNatTotalFiber_fst_le n pq).trans h⟩
  left_inv _ := rfl
  right_inv _ := rfl

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasFiniteCoproducts C]

/-- Finite coproducts supply the native total of a first-quadrant bicomplex. -/
theorem firstQuadrantHasTotal
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ) (ComplexShape.down ℕ)) :
    K.HasTotal (ComplexShape.down ℕ) :=
  hasTotalDownNat K

/-- For a nonnegative homological bicomplex K in a preadditive
category with finite coproducts, there is an isomorphism
Tot(K)_n ≅ ⨁_(p=0)^n K_(p,n−p).
It is the reindexing of the total-degree fiber by Fin(n+1). -/
noncomputable def firstQuadrantTotalXIso
    (K : HomologicalComplex₂ C (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)) (n : ℕ) :
    (K.total (ComplexShape.down ℕ)).X n ≅
      ∐ fun p : Fin (n + 1) => (K.X p.val).X (n - p.val) :=
  Sigma.whiskerEquiv
    (f := fun pq : NatTotalFiber n =>
      (K.X pq.val.1).X pq.val.2)
    (g := fun p : Fin (n + 1) =>
      (K.X p.val).X (n - p.val))
    (downNatTotalFiberEquivFin n)
    (fun pq => eqToIso (by
      have he : ((downNatTotalFiberEquivFin n) pq).val = pq.val.1 := rfl
      rw [he]
      congr 1
      have hpq := pq.property
      change pq.val.1 + pq.val.2 = n at hpq
      omega))

end HomologicalComplex₂

end
