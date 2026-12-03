/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel

/-!
# The cyclic projective plane of a perfect difference set

Let `D` be a finite subset of an abelian group `G` such that every nonzero element of `G` is a
difference `a - b` of elements of `D` for exactly one ordered pair `(a, b)`. The translates
`ℓ +ᵥ D` behave as the lines of a projective plane on the points of `G`: two distinct translates
meet in exactly one point (`card_vadd_finset_inter_vadd_finset_eq_one`), and two distinct points
lie on exactly one common translate (`existsUnique_mem_vadd_finset_and_mem`). In a finite group,
every point lies on exactly `|D|` translates (`card_filter_mem_vadd_finset`).

For `G = ZMod (m ^ 2 + m + 1)` and `|D| = m + 1`, such a `D` is a perfect difference set, and
`perfectDifferenceSet_translates_projectivePlane` collects the axioms of a finite projective
plane of order `m`: the `m ^ 2 + m + 1` translates are pairwise distinct, each has `m + 1`
points, each point lies on `m + 1` of them, two distinct translates meet in exactly one point and
two distinct points lie on exactly one common translate. Perfect difference sets of this size
exist for every prime power `m` by Singer's theorem
(`MetaMathlibExt.singer_cyclic_difference_set_exists`), whose conclusion is the hypothesis used
here.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060 (2020), Section 4.1: the definitions of
perfect difference sets and of finite projective planes (P1)–(P4), and the statement that the
translates of a perfect difference set are the lines of a finite projective plane of order `m`.
-/

open Finset Pointwise

namespace MetaMathlibExt

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Membership in a translate `ℓ +ᵥ D` of a finite set. -/
private lemma mem_vadd_finset_iff_sub_mem {D : Finset G} {ℓ x : G} :
    x ∈ ℓ +ᵥ D ↔ x - ℓ ∈ D := by
  rw [Finset.mem_vadd_finset]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa [vadd_eq_add] using ha
  · intro h
    exact ⟨x - ℓ, h, by simp [vadd_eq_add]⟩

/-- **Two translates of a difference set with unique differences meet in exactly one point.**
Let `D` be a finite subset of an abelian group `G` such that every nonzero `x : G` is `a - b` for
exactly one ordered pair `(a, b)` of elements of `D`. Then for `ℓ ≠ ℓ'` the translates `ℓ +ᵥ D`
and `ℓ' +ᵥ D` have exactly one common element.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060 (2020), Section 4.1: property (P3) of
the projective plane formed by the translates of a perfect difference set. -/
public theorem card_vadd_finset_inter_vadd_finset_eq_one {D : Finset G}
    (hD : ∀ x : G, x ≠ 0 → ∃! ab : D × D, (ab.1 : G) - (ab.2 : G) = x) {ℓ ℓ' : G} (h : ℓ ≠ ℓ') :
    ((ℓ +ᵥ D) ∩ (ℓ' +ᵥ D)).card = 1 := by
  obtain ⟨⟨a, b⟩, hab, huniq⟩ := hD (ℓ' - ℓ) (sub_ne_zero.mpr h.symm)
  rw [Finset.card_eq_one]
  refine ⟨ℓ + a, ?_⟩
  ext w
  simp only [Finset.mem_inter, mem_vadd_finset_iff_sub_mem, Finset.mem_singleton]
  constructor
  · rintro ⟨hw, hw'⟩
    have hpair := huniq (⟨w - ℓ, hw⟩, ⟨w - ℓ', hw'⟩) (by simp)
    have ha : w - ℓ = a := congrArg (fun p : D × D => (p.1 : G)) hpair
    rw [← ha]
    abel
  · rintro rfl
    refine ⟨by simp, ?_⟩
    have hb : (ℓ + a : G) - ℓ' = b := by
      have : (a : G) - b = ℓ' - ℓ := hab
      rw [← sub_eq_zero]
      rw [← sub_eq_zero] at this
      rw [← this]
      abel
    rw [hb]
    exact b.2

/-- **Two distinct points lie on exactly one common translate of a difference set.** Let `D` be a
finite subset of an abelian group `G` such that every nonzero `x : G` is `a - b` for exactly one
ordered pair `(a, b)` of elements of `D`. Then for `x ≠ y` there is exactly one `ℓ : G` with `x`
and `y` both in the translate `ℓ +ᵥ D`.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060 (2020), Section 4.1: property (P4) of
the projective plane formed by the translates of a perfect difference set. -/
public theorem existsUnique_mem_vadd_finset_and_mem {D : Finset G}
    (hD : ∀ x : G, x ≠ 0 → ∃! ab : D × D, (ab.1 : G) - (ab.2 : G) = x) {x y : G} (h : x ≠ y) :
    ∃! ℓ : G, x ∈ ℓ +ᵥ D ∧ y ∈ ℓ +ᵥ D := by
  obtain ⟨⟨a, b⟩, hab, huniq⟩ := hD (x - y) (sub_ne_zero.mpr h)
  have hab' : (a : G) - b = x - y := hab
  refine ⟨x - a, ⟨?_, ?_⟩, ?_⟩
  · rw [mem_vadd_finset_iff_sub_mem]
    simp
  · rw [mem_vadd_finset_iff_sub_mem]
    have : y - (x - a) = b := by
      rw [show y - (x - a) = (a : G) - (x - y) by abel, ← hab', sub_sub_cancel]
    rw [this]
    exact b.2
  · rintro ℓ ⟨hx, hy⟩
    rw [mem_vadd_finset_iff_sub_mem] at hx hy
    have hpair := huniq (⟨x - ℓ, hx⟩, ⟨y - ℓ, hy⟩) (by simp)
    have ha : x - ℓ = a := congrArg (fun p : D × D => (p.1 : G)) hpair
    rw [← ha]
    abel

/-- **Every point lies on `|D|` translates of a finite set.** In a finite abelian group `G`, for
every finite set `D` and every point `x`, exactly `|D|` of the translates `ℓ +ᵥ D`, `ℓ : G`,
contain `x`.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060 (2020), Section 4.1: property (P2) of
the projective plane formed by the translates of a perfect difference set. -/
public theorem card_filter_mem_vadd_finset [Fintype G] (D : Finset G) (x : G) :
    (Finset.univ.filter fun ℓ : G => x ∈ ℓ +ᵥ D).card = D.card := by
  refine Finset.card_bij' (fun ℓ _ => x - ℓ) (fun a _ => x - a) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simpa [mem_vadd_finset_iff_sub_mem] using hℓ
  · intro a ha
    simpa [mem_vadd_finset_iff_sub_mem] using ha
  · intro ℓ _
    simp
  · intro a _
    simp

end Group

section ZMod

variable {m : ℕ}

/-- **The translates of a perfect difference set form a projective plane of order `m`.** Let `m`
be a natural number and `D` an `(m + 1)`-element subset of `ZMod (m ^ 2 + m + 1)` such that every
nonzero residue is `a - b` for exactly one ordered pair `(a, b)` of elements of `D` (a perfect
difference set). Then the translates `ℓ +ᵥ D`, `ℓ : ZMod (m ^ 2 + m + 1)`, are the lines of a
finite projective plane of order `m` on the `m ^ 2 + m + 1` points of `ZMod (m ^ 2 + m + 1)`:

1. the translates are pairwise distinct, so there are `m ^ 2 + m + 1` of them;
2. (P1) every translate has `m + 1` points;
3. (P2) every point lies on exactly `m + 1` translates;
4. (P3) two distinct translates meet in exactly one point;
5. (P4) two distinct points lie on exactly one common translate.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060 (2020), Section 4.1: the definition of
a finite projective plane of order `m` by (P1)–(P4), and the statement that the translates of a
perfect difference set are its lines. -/
public theorem perfectDifferenceSet_translates_projectivePlane {D : Finset (ZMod (m ^ 2 + m + 1))}
    (hcard : D.card = m + 1)
    (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x) :
    Function.Injective (fun ℓ : ZMod (m ^ 2 + m + 1) => ℓ +ᵥ D) ∧
      (Finset.univ.image fun ℓ : ZMod (m ^ 2 + m + 1) => ℓ +ᵥ D).card = m ^ 2 + m + 1 ∧
      (∀ ℓ : ZMod (m ^ 2 + m + 1), (ℓ +ᵥ D).card = m + 1) ∧
      (∀ x : ZMod (m ^ 2 + m + 1),
        (Finset.univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) => x ∈ ℓ +ᵥ D).card = m + 1) ∧
      (∀ ℓ ℓ' : ZMod (m ^ 2 + m + 1), ℓ ≠ ℓ' → ((ℓ +ᵥ D) ∩ (ℓ' +ᵥ D)).card = 1) ∧
      (∀ x y : ZMod (m ^ 2 + m + 1), x ≠ y → ∃! ℓ : ZMod (m ^ 2 + m + 1),
        x ∈ ℓ +ᵥ D ∧ y ∈ ℓ +ᵥ D) := by
  have hinj : Function.Injective (fun ℓ : ZMod (m ^ 2 + m + 1) => ℓ +ᵥ D) := by
    intro ℓ ℓ' hℓ
    by_contra hne
    have h1 := card_vadd_finset_inter_vadd_finset_eq_one hD hne
    simp only at hℓ
    rw [hℓ, Finset.inter_self, Finset.card_vadd_finset, hcard] at h1
    have hm : m = 0 := by omega
    subst hm
    have hsub : Subsingleton (ZMod (0 ^ 2 + 0 + 1)) :=
      Fintype.card_le_one_iff_subsingleton.mp (by simp)
    exact hne (Subsingleton.elim ℓ ℓ')
  refine ⟨hinj, ?_, fun ℓ => by rw [Finset.card_vadd_finset, hcard], fun x => by
    rw [card_filter_mem_vadd_finset, hcard], fun ℓ ℓ' h =>
    card_vadd_finset_inter_vadd_finset_eq_one hD h, fun x y h =>
    existsUnique_mem_vadd_finset_and_mem hD h⟩
  rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ZMod.card]

end ZMod

end MetaMathlibExt
