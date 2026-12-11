/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Tauto

/-!
# Supports in the dyadic closure of quartet profiles

Each dyadic rule combines two four-leaf profiles sharing three taxa. Consequently an inference
cannot cross between regions intersecting in at most two taxa unless an earlier profile has
already crossed. The support argument does not require a network-realizability assumption.
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.QuartetInference

/-- A finite set of resolutions, with each resolution represented by the unordered set of its two
unordered sides. On a four-taxon support the sides of a resolution partition it into pairs. The
ambient data type does not impose well-formedness on arbitrary input data.
Sources: Frohn, Holtgrefe, van Iersel, Jones and Kelk, doi:10.1007/s00026-026-00830-0, Def. 2.4. -/
abbrev ProfileData (X : Type*) := Finset (Finset (Finset X))

/-- The singleton quartet profile `ab|cd`, represented by the sole resolution `{{a,b},{c,d}}`.
For its quartet interpretation the four taxa are distinct.
Sources: Frohn et al., doi:10.1007/s00026-026-00830-0, Def. 2.4. -/
def treeProfile {X : Type*} [DecidableEq X] (a b c d : X) : ProfileData X :=
  {{{a, b}, {c, d}}}

/-- The circular quartet profile `(abcd)`, containing the resolutions `ab|cd` and `ad|bc`.
For its circular-order interpretation the four taxa are distinct.
Sources: Frohn et al., doi:10.1007/s00026-026-00830-0, Def. 2.4. -/
def cycleProfile {X : Type*} [DecidableEq X] (a b c d : X) : ProfileData X :=
  {{{a, b}, {c, d}}, {{a, d}, {b, c}}}

/-- The support of `p` lies in `s`: both sides of every resolution in `p` are subsets of `s`.
Sources: Frohn et al., doi:10.1007/s00026-026-00830-0, notation following Def. 2.4. -/
def Within {X : Type*} (p : ProfileData X) (s : Finset X) : Prop :=
  ∀ t ∈ p, ∀ side ∈ t, side ⊆ s

private theorem tree_within {X : Type*} [DecidableEq X] {a b c d : X} {s : Finset X} :
    Within (treeProfile a b c d) s ↔ a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s := by
  simp [Within, treeProfile, Finset.insert_subset_iff, and_assoc]

private theorem cycle_within {X : Type*} [DecidableEq X] {a b c d : X} {s : Finset X} :
    Within (cycleProfile a b c d) s ↔ a ∈ s ∧ b ∈ s ∧ c ∈ s ∧ d ∈ s := by
  simp [Within, cycleProfile, Finset.insert_subset_iff] <;> tauto

/-- Single conclusions of the four dyadic rules: R1 and R3 each have two conclusions;
R2 and R4 each have one. The triadic rule R4* is not included.
Sources: Frohn et al., doi:10.1007/s00026-026-00830-0, §3.1 and Def. 3.6. -/
inductive Rule where
  | r1Left | r1Right | r2 | r3Left | r3Right | r4

/-- The two premises and one conclusion of `r` on five distinct taxa, with `a,b,c` naming the
three shared taxa, `d` the taxon in the first premise only, and `e` the taxon in the second only.
Only the names of the five variables have been permuted in each schema.
Sources: Frohn et al., doi:10.1007/s00026-026-00830-0, §3.1, rules R1–R4. -/
def Rule.quartets {X : Type*} [DecidableEq X] (r : Rule) (a b c d e : X) :
    ProfileData X × ProfileData X × ProfileData X :=
  match r with
  | .r1Left  => (treeProfile a d b c, treeProfile a b c e, treeProfile a d c e)
  | .r1Right => (treeProfile a d b c, treeProfile a b c e, treeProfile d b c e)
  | .r2      => (treeProfile a b c d, treeProfile a b c e, treeProfile a b d e)
  | .r3Left  => (cycleProfile a d b c, treeProfile a b c e, treeProfile a d c e)
  | .r3Right => (cycleProfile a d b c, treeProfile a b c e, treeProfile d b c e)
  | .r4      => (cycleProfile d a b c, treeProfile a b c e, cycleProfile d a b e)

/-- Membership in the dyadic closure of `seed`: an input profile, or the conclusion of one of
R1–R4 on five pairwise distinct taxa whose two premises have already been derived.
Sources: Frohn et al., doi:10.1007/s00026-026-00830-0, Def. 3.6. -/
inductive Derivable {X : Type*} [DecidableEq X] (seed : Set (ProfileData X)) : ProfileData X → Prop
  | given {p} (hp : p ∈ seed) : Derivable seed p
  | infer {a b c d e : X} (r : Rule) (hd : [a, b, c, d, e].Nodup)
      (first : Derivable seed (r.quartets a b c d e).1)
      (second : Derivable seed (r.quartets a b c d e).2.1) :
      Derivable seed (r.quartets a b c d e).2.2

/-- If distinct regions intersect in at most two taxa and each seed profile is supported inside
one region, then the support of every profile derived by R1–R4 is contained in a single region.
The regions need not be disjoint, exhaustive, or nonempty.
Sources: Derived here from Frohn et al., doi:10.1007/s00026-026-00830-0, rules R1–R4. -/
theorem Derivable.within_region {X I : Type*} [DecidableEq X] {seed : Set (ProfileData X)}
    {p : ProfileData X} (hp : Derivable seed p) (region : I → Finset X)
    (hsep : ∀ i j, i ≠ j → (region i ∩ region j).card ≤ 2)
    (hseed : ∀ q ∈ seed, ∃ i, Within q (region i)) : ∃ i, Within p (region i) := by
  induction hp with
  | given h => exact hseed _ h
  | @infer a b c d e r hd _ _ ih₁ ih₂ =>
    obtain ⟨i, hi⟩ := ih₁
    obtain ⟨j, hj⟩ := ih₂
    have h₁ : a ∈ region i ∧ b ∈ region i ∧ c ∈ region i ∧ d ∈ region i := by
      cases r <;> simp only [Rule.quartets, tree_within, cycle_within] at hi <;> tauto
    have h₂ : a ∈ region j ∧ b ∈ region j ∧ c ∈ region j ∧ e ∈ region j := by
      cases r <;> simpa only [Rule.quartets, tree_within] using hj
    have hij : i = j := by
      by_contra hne
      have sub : ({a, b, c} : Finset X) ⊆ region i ∩ region j := by
        simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff, Finset.mem_inter]
        tauto
      have hle := (Finset.card_le_card sub).trans (hsep i j hne)
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, not_or] at hd
      have hab : a ≠ b := by tauto
      have hac : a ≠ c := by tauto
      have hbc : b ≠ c := by tauto
      rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at hle
      contradiction
    subst j
    refine ⟨i, ?_⟩
    cases r <;> simp only [Rule.quartets, tree_within, cycle_within] <;> tauto

end Domains.Biology.Phylogenetics.QuartetInference
