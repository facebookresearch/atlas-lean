/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Limits.FiniteSupportedCoproduct
public import Mathlib.Algebra.Homology.TotalComplex
public import Mathlib.CategoryTheory.Abelian.Basic

/-!
# Existence of the original bounded product total

For an integer bicomplex $M$ in the opposite of an abelian category, assume
its second degree is nonnegative and its first degree is at least $b$.
The nonzero summands on total diagonal $n$ lie in the finite set
$\{(n-r,r):0\le r\le n-b\}$. The finite supported coproduct construction
therefore proves that the original total exists.

This construction uses the original bicomplex and its original total-index
function. It assumes no countable products, exactness of products, supplied
total object, or uniform resolution-length bound.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace HomologicalComplex₂

/-- **The original integer total diagonal.** Its indices are the original
pairs with sum $n$.

Source: derived here.
-/
abbrev originalIntegerDiagonal (n : ℤ) := {pq : ℤ × ℤ // pq.1 + pq.2 = n}

/-- **The original finite diagonal inclusion.** Resolution coordinate
$r<N$ is sent to the original pair $(n-r,r)$.

Source: derived here.
-/
def boundedOriginalDiagonalEmbedding (n : ℤ) (N : ℕ) : Fin N → originalIntegerDiagonal n :=
  fun r => ⟨(n - (r.val : ℤ), (r.val : ℤ)), by simp⟩

lemma boundedOriginalDiagonalEmbedding_injective (n : ℤ) (N : ℕ) :
    Function.Injective (boundedOriginalDiagonalEmbedding n N) := by
  intro r s h
  have hs : (r.val : ℤ) = (s.val : ℤ) := congrArg (fun q => q.val.2) h
  apply Fin.ext
  omega

variable {C : Type u} [Category.{v} C] [Abelian C]
variable (M : HomologicalComplex₂ Cᵒᵖ (.down ℤ) (.down ℤ))
variable (hneg : ∀ p q : ℤ, q < 0 → IsZero ((M.X p).X q))
variable (bound : ℤ) (hbelow : ∀ p q : ℤ, p < bound → IsZero ((M.X p).X q))

/-- **All original diagonal terms outside the finite support vanish.**
Negative second indices vanish by $h_{\mathrm{neg}}$; at large nonnegative
second indices the original first index is below $b$.

Source: derived here.
-/
include hneg hbelow in
lemma boundedOriginalDiagonal_isZero_outside (n : ℤ) (N : ℕ)
    (hN : n - bound < (N : ℤ)) (pq : originalIntegerDiagonal n)
    (hpq : ∀ r : Fin N, boundedOriginalDiagonalEmbedding n N r ≠ pq) :
    IsZero ((M.X pq.val.1).X pq.val.2) := by
  by_cases hq : pq.val.2 < 0
  · exact hneg _ _ hq
  have hq0 : 0 ≤ pq.val.2 := le_of_not_gt hq
  have hqnat : (pq.val.2.toNat : ℤ) = pq.val.2 := Int.toNat_of_nonneg hq0
  have heq : pq.val.1 + pq.val.2 = n := pq.property
  by_cases hr : pq.val.2.toNat < N
  · let r : Fin N := ⟨pq.val.2.toNat, hr⟩
    have h : boundedOriginalDiagonalEmbedding n N r = pq := by
      apply Subtype.ext
      apply Prod.ext
      · dsimp [boundedOriginalDiagonalEmbedding, r]
        omega
      · exact hqnat
    exact False.elim (hpq r h)
  · exact hbelow _ _ (by omega)

/-- **The original total exists under the actual lower support.** Each
original diagonal coproduct exists by finite support in the opposite
abelian category. No total or comparison is supplied as an input.

Source: derived here.
-/
include hneg hbelow in
def productTotalHasTotal_of_bounded_support : M.HasTotal (.down ℤ) := by
  change ∀ n : ℤ, HasCoproduct
    (fun pq : originalIntegerDiagonal n => (M.X pq.val.1).X pq.val.2)
  intro n
  let N : ℕ := (n - bound).toNat + 1
  have hN : n - bound < (N : ℤ) := by
    have ht := Int.self_le_toNat (n - bound)
    dsimp [N]
    omega
  exact hasCoproductOfFiniteSupport
    (fun pq : originalIntegerDiagonal n => (M.X pq.val.1).X pq.val.2)
    N (boundedOriginalDiagonalEmbedding n N) (boundedOriginalDiagonalEmbedding_injective n N)
    (boundedOriginalDiagonal_isZero_outside M hneg bound hbelow n N hN)

end HomologicalComplex₂
