/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.Savitch
public import Mathlib.Data.Fintype.Vector
public import Mathlib.Data.Set.Card

/-!
# Midpoint recursion on fixed-width codes

The answers the Savitch register program computes, as functions on bitstrings. For a width $W$
and an edge test `E` on bitstrings, `reachCode W E k u v` is Savitch's predicate `reachIn` at level
`k`
on the codes `u` and `v` of width $W$ (and `false` on bitstrings of another length), and
`anyPrefix g j μ` is the disjunction of `g (q ++ μ)` over the bitstrings `q` of length `j`, in the
order the program enumerates them. Reachability within `2 ^ W` steps among the $2^W$ codes is
reachability (`reachCode_iff_reflTransGen`).

## Main results

- `Cslib.Complexity.Savitch.reachCode_zero`, `Cslib.Complexity.Savitch.reachCode_succ`: the
  recursion.
- `Cslib.Complexity.Savitch.anyPrefix_iff`: the enumeration.
- `Cslib.Complexity.Savitch.reachCode_iff_reflTransGen`: level $W$ decides reachability.
-/

@[expose] public section

namespace Cslib.Complexity.Savitch

open Relation

/-- **Codes of width $W$:** the bitstrings of length $W$. -/
abbrev FixedCode (W : ℕ) : Type := {l : List Bool // l.length = W}

/-- The codes of width $W$ form a finite type. -/
instance instFintypeFixedCode (W : ℕ) : Fintype (FixedCode W) :=
  inferInstanceAs (Fintype (List.Vector Bool W))

/-- **Number of codes.** There are $2^W$ codes of width $W$. -/
theorem card_fixedCode (W : ℕ) : Fintype.card (FixedCode W) = 2 ^ W := by
  rw [show Fintype.card (FixedCode W) = Fintype.card (List.Vector Bool W) from rfl, card_vector,
    Fintype.card_bool]

/-- **Edges between codes.** For an edge test `E` on bitstrings, the relation on codes of width
$W$ that holds when `E` holds on their bitstrings. -/
def fixedCodeRel (W : ℕ) (E : List Bool → List Bool → Bool) (a b : FixedCode W) : Prop :=
  E a.1 b.1 = true

/-- Edges between codes are decidable. -/
instance instDecidableRelFixedCodeRel (W : ℕ) (E : List Bool → List Bool → Bool) :
    DecidableRel (fixedCodeRel W E) :=
  fun a b => inferInstanceAs (Decidable (E a.1 b.1 = true))

/-- **Savitch's predicate on bitstrings.** `reachCode W E k u v` is
`reachIn (fixedCodeRel W E) k u v` when
`u` and `v` have length $W$, and `false` otherwise. -/
def reachCode (W : ℕ) (E : List Bool → List Bool → Bool) (k : ℕ) (u v : List Bool) : Bool :=
  if h : u.length = W ∧ v.length = W then
    reachIn (fixedCodeRel W E) k (⟨u, h.1⟩ : FixedCode W) (⟨v, h.2⟩ : FixedCode W)
  else false

/-- **Unfolding on codes.** On bitstrings `u` and `v` of length $W$, `reachCode W E k u v` is
`reachIn (fixedCodeRel W E) k u v`. -/
theorem reachCode_eq {W : ℕ} {E : List Bool → List Bool → Bool} {k : ℕ} {u v : List Bool}
    (hu : u.length = W) (hv : v.length = W) :
    reachCode W E k u v = reachIn (fixedCodeRel W E) k (⟨u, hu⟩ : FixedCode W) ⟨v, hv⟩ := by
  simp [reachCode, hu, hv]

/-- **Level zero.** On bitstrings of length $W$, `reachCode W E 0 u v = (u = v) || E u v`. -/
theorem reachCode_zero {W : ℕ} {E : List Bool → List Bool → Bool} {u v : List Bool}
    (hu : u.length = W) (hv : v.length = W) : reachCode W E 0 u v = (decide (u = v) || E u v) := by
  rw [reachCode_eq hu hv]
  simp [reachIn, fixedCodeRel]

/-- **A positive level.** On bitstrings of length $W$, `reachCode W E (k + 1) u v` holds iff some
bitstring `m` of length $W$ has `reachCode W E k u m` and `reachCode W E k m v`. -/
theorem reachCode_succ {W : ℕ} {E : List Bool → List Bool → Bool} {k : ℕ} {u v : List Bool}
    (hu : u.length = W) (hv : v.length = W) :
    reachCode W E (k + 1) u v = true ↔
      ∃ m : List Bool, m.length = W ∧ reachCode W E k u m = true ∧ reachCode W E k m v = true := by
  rw [reachCode_eq hu hv]
  simp only [reachIn, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨m, hm⟩, h1, h2⟩
    exact ⟨m, hm, by rw [reachCode_eq hu hm]; exact h1, by rw [reachCode_eq hm hv]; exact h2⟩
  · rintro ⟨m, hm, h1, h2⟩
    rw [reachCode_eq hu hm] at h1
    rw [reachCode_eq hm hv] at h2
    exact ⟨(⟨m, hm⟩ : FixedCode W), h1, h2⟩

/-- **Enumeration.** `anyPrefix g j μ` is `g μ` for `j = 0`, and `anyPrefix g j (false :: μ) ||
anyPrefix g j (true :: μ)` for `j + 1`. -/
def anyPrefix (g : List Bool → Bool) : ℕ → List Bool → Bool
  | 0, μ => g μ
  | j + 1, μ => anyPrefix g j (false :: μ) || anyPrefix g j (true :: μ)

/-- **What the enumeration computes.** `anyPrefix g j μ` holds iff `g (q ++ μ)` holds for some
bitstring `q` of length `j`. -/
theorem anyPrefix_iff (g : List Bool → Bool) :
    ∀ (j : ℕ) (μ : List Bool), anyPrefix g j μ = true ↔ ∃ q : List Bool, q.length = j ∧
      g (q ++ μ) = true
  | 0, μ => by simp [anyPrefix]
  | j + 1, μ => by
    rw [anyPrefix, Bool.or_eq_true, anyPrefix_iff g j, anyPrefix_iff g j]
    constructor
    · rintro (⟨q, hq, hg⟩ | ⟨q, hq, hg⟩)
      · exact ⟨q ++ [false], by simp [hq], by simpa using hg⟩
      · exact ⟨q ++ [true], by simp [hq], by simpa using hg⟩
    · rintro ⟨q', hq', hg⟩
      have hne : q' ≠ [] := by rintro rfl; simp at hq'
      rw [← List.dropLast_append_getLast hne] at hg
      have hl : q'.dropLast.length = j := by simp [hq']
      cases hb : q'.getLast hne
      · exact Or.inl ⟨_, hl, by simpa [hb] using hg⟩
      · exact Or.inr ⟨_, hl, by simpa [hb] using hg⟩

/-- **Edges on bitstrings of width $W$.** `codeEdge W E a b` says that `a` and `b` have length $W$
and `E a b` holds. -/
def codeEdge (W : ℕ) (E : List Bool → List Bool → Bool) (a b : List Bool) : Prop :=
  a.length = W ∧ b.length = W ∧ E a b = true

/-- **Level $W$ decides reachability.** For bitstrings `u` and `v` of length $W$,
`reachCode W E W u v`
holds iff `v` is reachable from `u` by edges `codeEdge W E`. -/
theorem reachCode_iff_reflTransGen {W : ℕ} {E : List Bool → List Bool → Bool} {u v : List Bool}
    (hu : u.length = W) (hv : v.length = W) :
    reachCode W E W u v = true ↔ ReflTransGen (codeEdge W E) u v := by
  rw [reachCode_eq hu hv, reachIn_iff_relatesWithinSteps]
  constructor
  · rintro ⟨n, -, hn⟩
    exact hn.reflTransGen.lift (p := codeEdge W E) Subtype.val fun a b hab => ⟨a.2, b.2, hab⟩
  · intro h
    have hc : ReflTransGen (fixedCodeRel W E) (⟨u, hu⟩ : FixedCode W) ⟨v, hv⟩ := by
      suffices H : ∀ w, ReflTransGen (codeEdge W E) u w → ∀ hw : w.length = W,
          ReflTransGen (fixedCodeRel W E) (⟨u, hu⟩ : FixedCode W) ⟨w, hw⟩ from H v h hv
      intro w hw
      induction hw with
      | refl => intro _; exact .refl
      | tail _ hbc ih => exact fun hc => .tail (ih hbc.1) hbc.2.2
    obtain ⟨n, hn, hlt⟩ := hc.relatesInSteps_lt_encard
    refine ⟨n, ?_, hn⟩
    have h1 : {x | ReflTransGen (fixedCodeRel W E) (⟨u, hu⟩ : FixedCode W) x}.encard ≤
        ((Fintype.card (FixedCode W) : ℕ) : ℕ∞) := by
      rw [← ENat.card_eq_coe_fintype_card, ← Set.encard_univ]
      exact Set.encard_le_encard (Set.subset_univ _)
    rw [card_fixedCode] at h1
    have h2 : (n : ℕ∞) < ((2 ^ W : ℕ) : ℕ∞) := lt_of_lt_of_le hlt h1
    exact le_of_lt (by exact_mod_cast h2)

end Cslib.Complexity.Savitch
