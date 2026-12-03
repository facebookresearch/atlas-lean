/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Combinatorics.Configuration
public import Mathlib.Data.ZMod.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# The cyclic projective plane of a perfect difference set

Let `D` be a finite subset of an abelian group `G` such that every nonzero element of `G` is a
difference `a - b` of elements of `D` for exactly one ordered pair `(a, b)`. The translates
`ℓ +ᵥ D` behave as the lines of a projective plane on the points of `G`: two distinct translates
meet in exactly one point (`card_vadd_finset_inter_vadd_finset_eq_one`), and two distinct points
lie on exactly one common translate (`existsUnique_mem_vadd_finset_and_mem`). In a finite group,
exactly `|D|` shifts `ℓ` put a given point on `ℓ +ᵥ D` (`card_filter_mem_vadd_finset`).

For `G = ZMod (m ^ 2 + m + 1)` and `|D| = m + 1`, such a `D` is a perfect difference set, and
`perfectDifferenceSet_translates_projectivePlane` collects the axioms (P1)–(P4) of a finite
projective plane of order `m`: the `m ^ 2 + m + 1` translates are pairwise distinct, each has
`m + 1` points, each point lies on `m + 1` of them, two distinct translates meet in exactly one
point and two distinct points lie on exactly one common translate. For `m ≤ 1` this configuration
is degenerate. For `2 ≤ m`, the points and the lines `TranslateLine D` (the translates, recorded by
their shifts) form a projective plane in the sense of Mathlib's `Configuration.ProjectivePlane`
(`translateProjectivePlane`), of order `m` (`order_translateProjectivePlane`). Perfect difference
sets of this size exist for every prime power `m` by Singer's theorem
(`MetaMathlibExt.singer_cyclic_difference_set_exists`), whose conclusion is the hypothesis used
here.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-A: the
definitions of perfect difference sets and of finite projective planes (P1)–(P4), and the
statement, for a prime power `m` and attributed to Singer (1938), that the translates of a
perfect difference set are the lines of a finite projective plane of order `m`.
-/

open Finset Pointwise

namespace MetaMathlibExt

section Group

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Two translates of a difference set with unique differences meet in exactly one point.**
Let `D` be a finite subset of an abelian group `G` such that every nonzero `x : G` is `a - b` for
exactly one ordered pair `(a, b)` of elements of `D`. Then for `ℓ ≠ ℓ'` the translates `ℓ +ᵥ D`
and `ℓ' +ᵥ D` have exactly one common element.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-A:
property (P3) of the projective plane that the translates of a perfect difference set modulo
`m ^ 2 + m + 1` form, stated there for a prime power `m` and attributed to Singer (1938). -/
public theorem card_vadd_finset_inter_vadd_finset_eq_one {D : Finset G}
    (hD : ∀ x : G, x ≠ 0 → ∃! ab : D × D, (ab.1 : G) - (ab.2 : G) = x) {ℓ ℓ' : G} (h : ℓ ≠ ℓ') :
    ((ℓ +ᵥ D) ∩ (ℓ' +ᵥ D)).card = 1 := by
  obtain ⟨⟨a, b⟩, hab, huniq⟩ := hD (ℓ' - ℓ) (sub_ne_zero.mpr h.symm)
  rw [Finset.card_eq_one]
  refine ⟨ℓ + a, ?_⟩
  ext w
  simp only [Finset.mem_inter, ← Finset.neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub,
    Finset.mem_singleton]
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
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-A:
property (P4) of the projective plane that the translates of a perfect difference set modulo
`m ^ 2 + m + 1` form, stated there for a prime power `m` and attributed to Singer (1938). -/
public theorem existsUnique_mem_vadd_finset_and_mem {D : Finset G}
    (hD : ∀ x : G, x ≠ 0 → ∃! ab : D × D, (ab.1 : G) - (ab.2 : G) = x) {x y : G} (h : x ≠ y) :
    ∃! ℓ : G, x ∈ ℓ +ᵥ D ∧ y ∈ ℓ +ᵥ D := by
  obtain ⟨⟨a, b⟩, hab, huniq⟩ := hD (x - y) (sub_ne_zero.mpr h)
  have hab' : (a : G) - b = x - y := hab
  refine ⟨x - a, ⟨?_, ?_⟩, ?_⟩
  · rw [← Finset.neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub]
    simp
  · rw [← Finset.neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub]
    have : y - (x - a) = b := by
      rw [show y - (x - a) = (a : G) - (x - y) by abel, ← hab', sub_sub_cancel]
    rw [this]
    exact b.2
  · rintro ℓ ⟨hx, hy⟩
    rw [← Finset.neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub] at hx hy
    have hpair := huniq (⟨x - ℓ, hx⟩, ⟨y - ℓ, hy⟩) (by simp)
    have ha : x - ℓ = a := congrArg (fun p : D × D => (p.1 : G)) hpair
    rw [← ha]
    abel

/-- **Exactly `|D|` shifts put a given point on a translate of a finite set.** In a finite abelian
group `G`, for every finite set `D` and every point `x`, exactly `|D|` shifts `ℓ : G` satisfy
`x ∈ ℓ +ᵥ D`. Distinct shifts may give the same translate, so this counts shifts, not distinct
translates.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-A:
property (P2) of the projective plane that the translates of an `(m + 1)`-element perfect
difference set modulo `m ^ 2 + m + 1` form, stated there for a prime power `m` and attributed to
Singer (1938). -/
public theorem card_filter_mem_vadd_finset [Fintype G] (D : Finset G) (x : G) :
    (Finset.univ.filter fun ℓ : G => x ∈ ℓ +ᵥ D).card = D.card := by
  refine Finset.card_bij' (fun ℓ _ => x - ℓ) (fun a _ => x - a) ?_ ?_ ?_ ?_
  · intro ℓ hℓ
    simpa [← Finset.neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub] using hℓ
  · intro a ha
    simpa [← Finset.neg_vadd_mem_iff, vadd_eq_add, neg_add_eq_sub] using ha
  · intro ℓ _
    simp
  · intro a _
    simp

end Group

section ZMod

variable {m : ℕ}

/-- **The translates of a perfect difference set satisfy the projective-plane axioms (P1)–(P4).**
Let `m` be a natural number and `D` an `(m + 1)`-element subset of `ZMod (m ^ 2 + m + 1)` such
that every nonzero residue is `a - b` for exactly one ordered pair `(a, b)` of elements of `D` (a
perfect difference set). Then the translates `ℓ +ᵥ D`, `ℓ : ZMod (m ^ 2 + m + 1)`, are the lines
of a finite projective plane of order `m` on the `m ^ 2 + m + 1` points of
`ZMod (m ^ 2 + m + 1)`, in the sense of the axioms (P1)–(P4):

1. the translates are pairwise distinct, so there are `m ^ 2 + m + 1` of them;
2. (P1) every translate has `m + 1` points;
3. (P2) every point lies on exactly `m + 1` translates;
4. (P3) two distinct translates meet in exactly one point;
5. (P4) two distinct points lie on exactly one common translate.

For `m ≤ 1` the configuration is degenerate (for `m = 1` it is a triangle), so it is a projective
plane only in this sense; for `2 ≤ m` it is also a `Configuration.ProjectivePlane`
(`translateProjectivePlane`).

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-A: the
definition of a finite projective plane of order `m` by (P1)–(P4), and the statement, for a prime
power `m` and attributed to Singer (1938), that the translates of a perfect difference set are its
lines. -/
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


section Configuration

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- **Lines of the translates of a finite set.** For a finite subset `D` of an abelian group `G`,
the lines `ℓ +ᵥ D`, each recorded by its shift `ℓ : G`. A point `x : G` lies on the line of shift
`ℓ` exactly when `x ∈ ℓ +ᵥ D`.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-A: the
lines `D_ℓ = D + ℓ`. -/
@[ext]
public structure TranslateLine (D : Finset G) where
  -- The shift `ℓ` of the line `ℓ +ᵥ D`.
  shift : G

namespace TranslateLine

variable {D : Finset G}

public instance : Membership G (TranslateLine D) :=
  ⟨fun l x => x ∈ l.shift +ᵥ D⟩

public theorem mem_iff {l : TranslateLine D} {x : G} : x ∈ l ↔ x ∈ l.shift +ᵥ D :=
  Iff.rfl

-- Lines correspond to their shifts.
public def equivShift (D : Finset G) : TranslateLine D ≃ G where
  toFun := shift
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

public instance [Fintype G] : Fintype (TranslateLine D) :=
  Fintype.ofEquiv G (equivShift D).symm

end TranslateLine

variable {m : ℕ}

/-- **The cyclic projective plane of a perfect difference set, as a configuration.** Let `2 ≤ m`
and let `D` be an `(m + 1)`-element subset of `ZMod (m ^ 2 + m + 1)` such that every nonzero
residue is `a - b` for exactly one ordered pair `(a, b)` of elements of `D`. This is the
`Configuration.ProjectivePlane` structure on the points `ZMod (m ^ 2 + m + 1)` and the lines
`TranslateLine D`, whose intersection point of two distinct lines is the unique common point of
their translates and whose line through two distinct points is the unique translate containing
both.

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-A: the
finite projective plane of order `m`, defined there by (P1)–(P4), whose lines are the translates
of a perfect difference set, stated there for a prime power `m` and attributed to Singer (1938).
-/
@[instance_reducible]
public noncomputable def translateProjectivePlane {D : Finset (ZMod (m ^ 2 + m + 1))} (hm : 2 ≤ m)
    (hcard : D.card = m + 1)
    (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x) :
    Configuration.ProjectivePlane (ZMod (m ^ 2 + m + 1)) (TranslateLine D) :=
  have hP := perfectDifferenceSet_translates_projectivePlane hcard hD
  have hlt : m + 1 < (Finset.univ : Finset (ZMod (m ^ 2 + m + 1))).card := by
    rw [Finset.card_univ, ZMod.card]
    nlinarith
  have hlt2 : (m + 1) + (m + 1) < (Finset.univ : Finset (ZMod (m ^ 2 + m + 1))).card := by
    rw [Finset.card_univ, ZMod.card]
    nlinarith
  have hshift : ∀ {l₁ l₂ : TranslateLine D}, l₁ ≠ l₂ → l₁.shift ≠ l₂.shift :=
    fun h h' => h (TranslateLine.ext h')
  have hpt : ∀ {l₁ l₂ : TranslateLine D}, l₁ ≠ l₂ →
      ∃ a, (l₁.shift +ᵥ D) ∩ (l₂.shift +ᵥ D) = {a} :=
    fun h => Finset.card_eq_one.mp (hP.2.2.2.2.1 _ _ (hshift h))
  { exists_point := fun l => by
      obtain ⟨x, -, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := l.shift +ᵥ D) (t := Finset.univ) (by rw [hP.2.2.1]; exact hlt)
      exact ⟨x, hx⟩
    exists_line := fun x => by
      obtain ⟨ℓ, -, hℓ⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := Finset.univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) => x ∈ ℓ +ᵥ D)
        (t := Finset.univ) (by rw [hP.2.2.2.1]; exact hlt)
      exact ⟨⟨ℓ⟩, fun h => hℓ (by simpa [TranslateLine.mem_iff] using h)⟩
    eq_or_eq := fun {p₁ p₂ l₁ l₂} h₁ h₂ h₃ h₄ => by
      by_cases hp : p₁ = p₂
      · exact Or.inl hp
      · refine Or.inr (by_contra fun hl => hp ?_)
        exact Finset.card_le_one.mp (hP.2.2.2.2.1 _ _ (hshift hl)).le p₁
          (Finset.mem_inter.mpr ⟨h₁, h₃⟩) p₂ (Finset.mem_inter.mpr ⟨h₂, h₄⟩)
    mkPoint := fun h => (hpt h).choose
    mkPoint_ax := fun h =>
      Finset.mem_inter.mp (Finset.eq_singleton_iff_unique_mem.mp (hpt h).choose_spec).1
    mkLine := fun h => ⟨(hP.2.2.2.2.2 _ _ h).exists.choose⟩
    mkLine_ax := fun h => (hP.2.2.2.2.2 _ _ h).exists.choose_spec
    exists_config := by
      -- Two lines `l₂ ≠ l₃` meet at `p₂`; `p₃ ≠ p₂` lies on `l₂`; `p₁` lies on neither line; and
      -- `l₁` passes through neither `p₂` nor `p₃`.
      have h01 : (0 : ZMod (m ^ 2 + m + 1)) ≠ 1 := by
        intro h
        have := congrArg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_one_eq_one_mod, Nat.one_mod_eq_one.mpr (by nlinarith)] at this
        exact zero_ne_one this
      obtain ⟨p₂, hp₂⟩ := Finset.card_eq_one.mp (hP.2.2.2.2.1 0 1 h01)
      have hp₂mem := Finset.mem_inter.mp (hp₂ ▸ Finset.mem_singleton_self p₂)
      obtain ⟨p₃, hp₃, hp₃ne⟩ := Finset.exists_mem_ne
        (s := (0 : ZMod (m ^ 2 + m + 1)) +ᵥ D) (by rw [hP.2.2.1]; omega) p₂
      have hp₃l₃ : p₃ ∉ (1 : ZMod (m ^ 2 + m + 1)) +ᵥ D := fun h =>
        hp₃ne (Finset.mem_singleton.mp (hp₂ ▸ Finset.mem_inter.mpr ⟨hp₃, h⟩))
      obtain ⟨p₁, -, hp₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := ((0 : ZMod (m ^ 2 + m + 1)) +ᵥ D) ∪ ((1 : ZMod (m ^ 2 + m + 1)) +ᵥ D))
        (t := Finset.univ) (lt_of_le_of_lt (Finset.card_union_le _ _)
          (by rw [hP.2.2.1, hP.2.2.1]; exact hlt2))
      obtain ⟨ℓ₁, -, hℓ₁⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (s := (Finset.univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) => p₂ ∈ ℓ +ᵥ D) ∪
          (Finset.univ.filter fun ℓ : ZMod (m ^ 2 + m + 1) => p₃ ∈ ℓ +ᵥ D))
        (t := Finset.univ) (lt_of_le_of_lt (Finset.card_union_le _ _)
          (by rw [hP.2.2.2.1, hP.2.2.2.1]; exact hlt2))
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at hp₁ hℓ₁
      exact ⟨p₁, p₂, p₃, ⟨ℓ₁⟩, ⟨0⟩, ⟨1⟩, hp₁.1, hp₁.2, hℓ₁.1, hp₂mem.1, hp₂mem.2, hℓ₁.2, hp₃,
        hp₃l₃⟩ }

/-- **The cyclic projective plane of a perfect difference set has order `m`.** Let `2 ≤ m` and let
`D` be an `(m + 1)`-element subset of `ZMod (m ^ 2 + m + 1)` such that every nonzero residue is
`a - b` for exactly one ordered pair `(a, b)` of elements of `D`. Then the projective plane
`translateProjectivePlane` on the points `ZMod (m ^ 2 + m + 1)` and the lines `TranslateLine D`
has order `m` (`Configuration.ProjectivePlane.order`).

Source: Y.-J. Lin, C.-H. Yu, T.-H. Liu and C.-S. Chang, *Constructions and comparisons of pooling
matrices for pooled testing of COVID-19*, arXiv:2010.00060, version 2 (2021), Section IV-A: the
translates of a perfect difference set are the lines of a finite projective plane of order `m`,
stated there for a prime power `m` and attributed to Singer (1938). -/
public theorem order_translateProjectivePlane {D : Finset (ZMod (m ^ 2 + m + 1))} (hm : 2 ≤ m)
    (hcard : D.card = m + 1)
    (hD : ∀ x : ZMod (m ^ 2 + m + 1), x ≠ 0 →
      ∃! ab : D × D, (ab.1 : ZMod (m ^ 2 + m + 1)) - (ab.2 : ZMod (m ^ 2 + m + 1)) = x) :
    letI := translateProjectivePlane hm hcard hD
    Configuration.ProjectivePlane.order (ZMod (m ^ 2 + m + 1)) (TranslateLine D) = m := by
  let := translateProjectivePlane hm hcard hD
  have h := Configuration.ProjectivePlane.lineCount_eq (TranslateLine D) (0 : ZMod (m ^ 2 + m + 1))
  have hc : Configuration.lineCount (TranslateLine D) (0 : ZMod (m ^ 2 + m + 1)) = m + 1 := by
    rw [Configuration.lineCount, Nat.card_congr (Equiv.subtypeEquiv
      (p := fun l : TranslateLine D => (0 : ZMod (m ^ 2 + m + 1)) ∈ l)
      (q := fun ℓ : ZMod (m ^ 2 + m + 1) => (0 : ZMod (m ^ 2 + m + 1)) ∈ ℓ +ᵥ D)
      (TranslateLine.equivShift D) (fun _ => Iff.rfl)), Nat.card_eq_fintype_card,
      Fintype.card_subtype,
      card_filter_mem_vadd_finset, hcard]
  omega

end Configuration

end MetaMathlibExt
