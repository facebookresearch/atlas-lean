/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Solvable

/-!
# Solvability and subnormal series with abelian factors

For any group, solvability is equivalent to the existence of a finite subnormal series from the
whole group to the identity with abelian factors. The derived series lies termwise below every
such series and is itself such a series whenever truncated at a term that is trivial.

## References

* J. S. Milne, *Group Theory*, version 4.01 (2025), Chapter 6, pp. 90, 92–93,
  [Proposition 6.10 and the paragraph following it](https://www.jmilne.org/math/CourseNotes/GT.pdf).
-/

public section

namespace MathlibExt.GroupTheory

open scoped commutatorElement

/-- **An abelian-factor subnormal series.** A length-`n` chain of subgroups of a group `G`, from
`⊤` to `⊥`, with each term normal in its predecessor and each corresponding quotient abelian.
Equal successive terms are allowed. Length zero is possible only for a trivial group. -/
structure AbelianSubnormalSeries (G : Type*) [Group G] (n : ℕ) where
  /-- The `n + 1` terms of the series in descending order. -/
  term : Fin (n + 1) → Subgroup G
  /-- The first term is the whole group. -/
  first_eq_top : term 0 = ⊤
  /-- The last term is the trivial subgroup. -/
  last_eq_bot : term (Fin.last n) = ⊥
  /-- Each term is contained in its predecessor. -/
  step_le (i : Fin n) : term i.succ ≤ term i.castSucc
  /-- Each term is normal as a subgroup of its predecessor. -/
  step_normal (i : Fin n) : ((term i.succ).subgroupOf (term i.castSucc)).Normal
  /-- The quotient of each term by its successor is abelian. -/
  factor_comm (i : Fin n) :
    letI := step_normal i
    IsMulCommutative (term i.castSucc ⧸ (term i.succ).subgroupOf (term i.castSucc))

variable {G : Type*} [Group G]

private theorem derivedSeries_le_term {n : ℕ} (S : AbelianSubnormalSeries G n)
    (i : Fin (n + 1)) : Subgroup.derivedSeries G i ≤ S.term i := by
  induction i using Fin.induction with
  | zero => rw [S.first_eq_top]; exact le_top
  | succ i ih =>
    let _ := S.step_normal i
    have hab := Subgroup.Normal.quotient_commutative_iff_commutator_le.mp (S.factor_comm i)
    have hle : ⁅S.term i.castSucc, S.term i.castSucc⁆ ≤ S.term i.succ := by
      rw [← Subgroup.map_subtype_commutator]
      exact Subgroup.map_le_iff_le_comap.mpr hab
    exact (Subgroup.commutator_mono ih ih).trans hle

private def abelianSubnormalSeriesOfDerivedSeries {n : ℕ} (h : Subgroup.derivedSeries G n = ⊥) :
    AbelianSubnormalSeries G n where
  term i := Subgroup.derivedSeries G i
  first_eq_top := Subgroup.derivedSeries_zero G
  last_eq_bot := h
  step_le i := Subgroup.derivedSeries_antitone G (Nat.le_succ i.val)
  step_normal i := (Subgroup.derivedSeries G (i.val + 1)).normal_of_characteristic.comap _
  factor_comm i := by
    apply Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr
    apply Subgroup.map_le_iff_le_comap.mp
    rw [Subgroup.map_subtype_commutator]
    exact le_of_eq (Subgroup.derivedSeries_succ G i.val).symm

/-- **Solvability by a subnormal series with abelian factors.** A group `G` (not necessarily
finite) is solvable if and only if it has a finite subnormal series from `⊤` to `⊥` with
abelian factors. For every such series `S`, the `i`th derived subgroup is contained in the
`i`th term of `S`. Moreover a series of length `n` exists exactly when the `n`th derived subgroup
is trivial, so truncating the derived series at its first trivial term gives a shortest such series.
Repeated terms and length zero are allowed. See Milne, *Group Theory*, Proposition 6.10,
pp. 92–93. -/
theorem isSolvable_iff_exists_abelianSubnormalSeries (G : Type*) [Group G] :
    (Group.IsSolvable G ↔ ∃ n, Nonempty (AbelianSubnormalSeries G n)) ∧
      (∀ (n : ℕ) (S : AbelianSubnormalSeries G n) (i : Fin (n + 1)),
        Subgroup.derivedSeries G i ≤ S.term i) ∧
      (∀ n, Subgroup.derivedSeries G n = ⊥ → ∃ S : AbelianSubnormalSeries G n,
        ∀ i, S.term i = Subgroup.derivedSeries G i) := by
  have hlength (n : ℕ) :
      Subgroup.derivedSeries G n = ⊥ ↔ Nonempty (AbelianSubnormalSeries G n) := by
    refine ⟨fun h => ⟨abelianSubnormalSeriesOfDerivedSeries h⟩, ?_⟩
    rintro ⟨S⟩
    have h := derivedSeries_le_term S (Fin.last n)
    rw [S.last_eq_bot] at h
    exact le_bot_iff.mp h
  refine ⟨(Group.isSolvable_def G).trans (exists_congr hlength), fun _ => derivedSeries_le_term, ?_⟩
  exact fun _ h => ⟨abelianSubnormalSeriesOfDerivedSeries h, fun _ => rfl⟩

end MathlibExt.GroupTheory
