/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Tactic

/-!
# A finite prime-value test against lower-degree factorizations

If an integer product is a unit or has prime absolute value, one factor is a unit. For a
nonconstant polynomial of degree $e$, at most $2e$ integers can give either unit value.

## References

* Keith Conrad, *Patterns in primes*, Theorem 2.8, p. 4,
  <https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf>.
-/

namespace MathlibExt.NumberTheory

open Polynomial Finset

private lemma unit_values (f : ℤ[X]) (h : 0 < f.natDegree) (S : Finset ℤ) :
    (S.filter fun n ↦ IsUnit (f.eval n)).card ≤ 2 * f.natDegree := by
  classical
  have bound (a : ℤ) : (S.filter fun n ↦ f.eval n = a).card ≤ f.natDegree := by
    have hn : f - C a ≠ 0 := fun he ↦ by
      have := congrArg natDegree (sub_eq_zero.mp he); simp at this; omega
    apply le_trans (card_le_degree_of_subset_roots (p := f-C a) ?_)
    · exact (natDegree_sub_le ..).trans (by simp)
    intro n hn'; have eq := (mem_filter.mp (show n ∈ S.filter (fun n ↦ f.eval n = a) from hn')).2
    apply (mem_roots hn).mpr; simp [IsRoot,eq]
  let A := S.filter fun n ↦ f.eval n=1; let B := S.filter fun n ↦ f.eval n= -1
  have sub : S.filter (fun n ↦ IsUnit (f.eval n)) ⊆ A∪B := by
    intro n hn; obtain ⟨hx,hy⟩ := mem_filter.mp hn
    rcases Int.isUnit_iff.mp hy with h|h
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hx,h⟩)
  exact (card_le_card sub).trans ((card_union_le ..).trans (by linarith [bound 1,bound (-1)]))

/-- **Prime or unit values at more than twice the degree exclude lower-degree factors.**
Let $f$ be an integer polynomial of positive degree $d$. If $|f(n)|$ is $1$ or prime for
at least $2d+1$ distinct integers $n$, then $f$ cannot be a product of two lower-degree
integer polynomials. This conclusion does not rule out a nonunit constant content.

Source: Keith Conrad, *Patterns in primes*, Theorem 2.8 and proof, p. 4,
<https://kconrad.math.uconn.edu/blurbs/ugradnumthy/prime-patterns-1.pdf>. -/
public theorem prime_value_factor_test (f : ℤ[X]) (hd : 0 < f.natDegree) (S : Finset ℤ)
    (hs : 2 * f.natDegree < S.card)
    (hv : ∀ n ∈ S, (f.eval n).natAbs = 1 ∨ (f.eval n).natAbs.Prime) :
    ¬ ∃ g h : ℤ[X], f = g * h ∧ g.natDegree < f.natDegree ∧ h.natDegree < f.natDegree := by
  classical
  rintro ⟨g,h,rfl,hg,hh⟩
  have gz : g ≠ 0 := by intro H; simp [H] at hg
  have hz : h ≠ 0 := by intro H; simp [H] at hh
  rw [natDegree_mul gz hz] at *
  let A := S.filter fun n ↦ IsUnit (g.eval n); let B := S.filter fun n ↦ IsUnit (h.eval n)
  have cover : S ⊆ A ∪ B := by
    intro n hn; have hp := hv n hn; rw [eval_mul] at hp
    have hu : IsUnit (g.eval n) ∨ IsUnit (h.eval n) := by
      rcases hp with hp|hp
      · exact Or.inl (isUnit_of_mul_isUnit_left (Int.isUnit_iff_natAbs_eq.mpr hp))
      · exact (Int.prime_iff_natAbs_prime.mpr hp).irreducible.isUnit_or_isUnit rfl
    rcases hu with H|H
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,H⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hn,H⟩)
  have H := (card_le_card cover).trans (card_union_le A B)
  have H1 := unit_values g (by omega) S; have H2 := unit_values h (by omega) S
  dsimp [A,B] at H; omega

end MathlibExt.NumberTheory
