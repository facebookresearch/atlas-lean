/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.GroupTheory.PresentedGroup

/-!
# Baumslag–Solitar groups

For positive integers `m` and `n`, `BaumslagSolitar m n` is the group on two generators `a, b`
with the single defining relation `b * a ^ m * b⁻¹ = a ^ n`.

## References

* Clara Löh, *Geometric Group Theory*, lecture notes, Universität Regensburg, summer semester
  2022, version of July 29, 2022, Example 1.2.22,
  https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf.
-/

@[expose] public section

namespace MetaMathlibExt

local notation "a₀" => FreeGroup.of (0 : Fin 2)
local notation "b₀" => FreeGroup.of (1 : Fin 2)
local notation "rels(" m "," n ")" =>
  ({b₀ * a₀ ^ (m : ℕ) * b₀⁻¹ * (a₀ ^ (n : ℕ))⁻¹} : Set (FreeGroup (Fin 2)))

/-- **Baumslag–Solitar group.** For positive integers `m, n`, `BaumslagSolitar m n` is the
quotient of the free group on `a = 0` and `b = 1` in `Fin 2` by the normal closure of the
single relator `b * a ^ m * b⁻¹ * (a ^ n)⁻¹`. Thus the relation is `b * a ^ m * b⁻¹ = a ^ n`,
with `m` on the conjugated side. See Löh, *Geometric Group Theory* (2022), Example 1.2.22. -/
def BaumslagSolitar (m n : ℕ+) : Type := PresentedGroup rels(m, n)

namespace BaumslagSolitar

instance (m n : ℕ+) : Group (BaumslagSolitar m n) :=
  inferInstanceAs (Group (PresentedGroup rels(m, n)))

/-- **Baumslag–Solitar generators.** For positive `m, n`, `of m n 0` is the image of the free
generator `a` and `of m n 1` is the image of `b` under the presentation quotient. -/
def of (m n : ℕ+) (i : Fin 2) : BaumslagSolitar m n := PresentedGroup.of i

/-- **Baumslag–Solitar relation.** For positive `m, n`, conjugating the `m`th power of the
first generator by the second generator gives the `n`th power of the first generator. -/
theorem conj_pow (m n : ℕ+) :
    of m n 1 * of m n 0 ^ (m : ℕ) * (of m n 1)⁻¹ = of m n 0 ^ (n : ℕ) := by
  simpa only [of, PresentedGroup.of, map_mul, map_pow, map_inv] using!
    (PresentedGroup.mk_eq_mk_of_mul_inv_mem (rels := rels(m, n))
      (x := b₀ * a₀ ^ (m : ℕ) * b₀⁻¹) (y := a₀ ^ (n : ℕ)) (Set.mem_singleton _))

/-- **Homomorphisms from a Baumslag–Solitar group.** For positive `m, n` and a group `G`,
if `x, y : G` satisfy `y * x ^ m * y⁻¹ = x ^ n`, there is a unique homomorphism from
`BaumslagSolitar m n` to `G` taking the first generator to `x` and the second to `y`. -/
theorem existsUnique_hom {m n : ℕ+} {G : Type*} [Group G] {x y : G}
    (h : y * x ^ (m : ℕ) * y⁻¹ = x ^ (n : ℕ)) :
    ∃! f : BaumslagSolitar m n →* G, f (of m n 0) = x ∧ f (of m n 1) = y := by
  let images (i : Fin 2) : G := if i = 0 then x else y
  have hrels : ∀ r ∈ rels(m, n), FreeGroup.lift images r = 1 := by
    intro r hr
    rw [Set.mem_singleton_iff] at hr
    subst r
    simp [images, h]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  have hx0 : PresentedGroup.toGroup hrels (PresentedGroup.of 0) = x := by
    simpa only [images, ↓reduceIte] using PresentedGroup.toGroup.of hrels (x := 0)
  have hy1 : PresentedGroup.toGroup hrels (PresentedGroup.of 1) = y := by
    simpa only [images, h10, ite_false] using PresentedGroup.toGroup.of hrels (x := 1)
  refine ⟨PresentedGroup.toGroup hrels, ⟨hx0, hy1⟩, ?_⟩
  rintro g ⟨hx, hy⟩
  apply PresentedGroup.ext
  exact Fin.forall_fin_two.mpr ⟨hx.trans hx0.symm, hy.trans hy1.symm⟩

end BaumslagSolitar

end MetaMathlibExt
