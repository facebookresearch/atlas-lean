/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.SuffixPrefixMatch
public meta import CSLibExt.Bioinformatics.Assembly.SuffixPrefixMatch
public import Mathlib.Data.Finset.Prod
public meta import Mathlib.Data.Finset.Prod

/-!
# Transitive suffix–prefix match tests

DNA reads are lists over `Fin 4`, with `A = 0`, `C = 1`, `G = 2` and `T = 3`.

Executed fixtures, each decided: the read set `{ACG, CGT, GTA, TTG}` is prefix- and suffix-free,
and its SPMs are exactly `⟨ACG, CGT, 2⟩`, `⟨CGT, GTA, 2⟩`, `⟨ACG, GTA, 1⟩`, `⟨TTG, GTA, 1⟩`,
`⟨CGT, TTG, 1⟩` and `⟨GTA, ACG, 1⟩`, with no match of length `0` or of length `min |r| |t|`;
`⟨ACG, GTA, 1⟩` is transitive through `CGT`, and the other five are irreducible. The left context
`LC(CGT, 2) = C` is a suffix of `LC(ACG, 1) = AC`, and not of `LC(TTG, 1) = TT`. The SPMs ending
at `GTA` are `⟨CGT, GTA, 2⟩` and the two of length `1`, which tie. In the read set
`{GACA, ACAC}`, the SPM `⟨GACA, ACAC, 1⟩` is transitive only through the self-overlap
`⟨ACAC, ACAC, 2⟩`, which is irreducible.

The hypotheses are needed. In `{CG, CGT, GTA}`, where `CG` is a prefix of `CGT`, the irreducible
SPM `⟨CGT, GTA, 2⟩` meets the three conditions of Theorem 1 for `⟨CG, GTA, 1⟩` with
`|CG| - 1 = |CGT| - 2`, but `⟨CG, GTA, 1⟩` is irreducible. In `{CG, ACG, GTA}`, where `CG` is a
suffix of `ACG`, the list `(CG, 1), (ACG, 1)` of the SPMs ending at `GTA` has
`LC(CG, 1) = C` a suffix of `LC(ACG, 1) = AC` for its first, irreducible SPM, but
`⟨ACG, GTA, 1⟩` is irreducible.

Closed checks: the three clauses of `transitiveSPM_leftContext` instantiated on the first read set
(the classification for both orders of the tie) and the classification on the second, and
`exists_sorted` on the first.
-/

@[expose] public section

open Cslib.Bioinformatics.Assembly.SuffixPrefixMatch

namespace CSLibExtTest.Bioinformatics.Assembly.SuffixPrefixMatch

/-- `ACG`. -/
def acg : List (Fin 4) := [0, 1, 2]

/-- `CGT`. -/
def cgt : List (Fin 4) := [1, 2, 3]

/-- `GTA`. -/
def gta : List (Fin 4) := [2, 3, 0]

/-- `TTG`. -/
def ttg : List (Fin 4) := [3, 3, 2]

/-- The read set `{ACG, CGT, GTA, TTG}`. -/
def reads₁ : Finset (List (Fin 4)) := {acg, cgt, gta, ttg}

theorem free₁ : ∀ r ∈ (reads₁ : Set (List (Fin 4))), ∀ s ∈ (reads₁ : Set (List (Fin 4))),
    r <+: s ∨ r <:+ s → r = s := by
  simpa only [Finset.mem_coe] using (by decide : ∀ r ∈ reads₁, ∀ s ∈ reads₁,
    r <+: s ∨ r <:+ s → r = s)

-- The SPMs of `reads₁`, and matches of the excluded lengths `0` and `min |r| |t|`.
example : IsSPM (reads₁ : Set (List (Fin 4))) acg cgt 2 := by decide
example : IsSPM (reads₁ : Set (List (Fin 4))) cgt gta 2 := by decide
example : IsSPM (reads₁ : Set (List (Fin 4))) acg gta 1 := by decide
example : IsSPM (reads₁ : Set (List (Fin 4))) ttg gta 1 := by decide
example : IsSPM (reads₁ : Set (List (Fin 4))) cgt ttg 1 := by decide
example : IsSPM (reads₁ : Set (List (Fin 4))) gta acg 1 := by decide
example : ¬IsSPM (reads₁ : Set (List (Fin 4))) acg gta 2 := by decide
example : ¬IsSPM (reads₁ : Set (List (Fin 4))) acg cgt 0 := by decide
example : ¬IsSPM (reads₁ : Set (List (Fin 4))) acg acg 3 := by decide

-- `⟨ACG, GTA, 1⟩` is transitive through `⟨ACG, CGT, 2⟩` and `⟨CGT, GTA, 2⟩`, as `2 + 2 = 3 + 1`.
example : IsTransitiveSPM (reads₁ : Set (List (Fin 4))) acg gta 1 := by decide
example : IsTransitiveSPM (reads₁ : Set (List (Fin 4))) acg gta 1 :=
  ⟨by decide, cgt, 2, 2, by decide, by decide, rfl⟩
example : IsIrreducibleSPM (reads₁ : Set (List (Fin 4))) cgt gta 2 := by decide
example : IsIrreducibleSPM (reads₁ : Set (List (Fin 4))) ttg gta 1 := by decide
example : IsIrreducibleSPM (reads₁ : Set (List (Fin 4))) acg cgt 2 := by decide

-- Left contexts.
#guard acg.rdrop 1 = [0, 1]
#guard cgt.rdrop 2 = [1]
#guard ttg.rdrop 1 = [3, 3]
example : cgt.rdrop 2 <:+ acg.rdrop 1 := by decide
example : ¬cgt.rdrop 2 <:+ ttg.rdrop 1 := by decide

-- Theorem 1: `⟨ACG, GTA, 1⟩` is derived from the irreducible SPM `⟨CGT, GTA, 2⟩`.
example : IsTransitiveSPM (reads₁ : Set (List (Fin 4))) acg gta 1 :=
  ((transitiveSPM_leftContext free₁).1 acg gta 1 (by decide)).2
    ⟨cgt, 2, by decide, by decide, by decide, by decide⟩

-- The suffix test on left contexts is the conjunction of the last two conditions.
example : cgt.length - 2 ≤ acg.length - 1 ∧
    cgt.take (cgt.length - 2) =
      (acg.take (acg.length - 1)).drop (acg.length - 1 - (cgt.length - 2)) :=
  ((transitiveSPM_leftContext free₁).2.1 acg cgt gta 1 2 (by decide) (by decide)).2 (by decide)

-- The SPMs ending at `t`, as a `Finset`.
def spmsEndingAt (R : Finset (List (Fin 4))) (t : List (Fin 4)) : Finset (List (Fin 4) × ℕ) :=
  (R ×ˢ Finset.range t.length).filter fun p => IsSPM (R : Set (List (Fin 4))) p.1 t p.2

theorem mem_spmsEndingAt {R : Finset (List (Fin 4))} {t : List (Fin 4)} {p : List (Fin 4) × ℕ} :
    p ∈ spmsEndingAt R t ↔ IsSPM (R : Set (List (Fin 4))) p.1 t p.2 := by
  simp only [spmsEndingAt, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  exact ⟨fun h => h.2, fun h => ⟨⟨h.left_mem, h.lt_length_right⟩, h⟩⟩

theorem listing {R : Finset (List (Fin 4))} {t : List (Fin 4)} {L : List (List (Fin 4) × ℕ)}
    (h : L.toFinset = spmsEndingAt R t) (p : List (Fin 4) × ℕ) :
    p ∈ L ↔ IsSPM (R : Set (List (Fin 4))) p.1 t p.2 := by
  rw [← mem_spmsEndingAt, ← h, List.mem_toFinset]

/-- The SPMs ending at `GTA`, by non-increasing length. -/
def intoGTA : List (List (Fin 4) × ℕ) := [(cgt, 2), (acg, 1), (ttg, 1)]

/-- The same SPMs, with the tie in the other order. -/
def intoGTA' : List (List (Fin 4) × ℕ) := [(cgt, 2), (ttg, 1), (acg, 1)]

-- These six are all the SPMs of `reads₁`; only `⟨ACG, GTA, 1⟩` is transitive.
example : reads₁.biUnion (fun t => (spmsEndingAt reads₁ t).image fun p => (p.1, t, p.2)) =
    {(acg, cgt, 2), (cgt, gta, 2), (acg, gta, 1), (ttg, gta, 1), (cgt, ttg, 1), (gta, acg, 1)} := by
  decide
example : IsIrreducibleSPM (reads₁ : Set (List (Fin 4))) cgt ttg 1 := by decide
example : IsIrreducibleSPM (reads₁ : Set (List (Fin 4))) gta acg 1 := by decide

example : intoGTA.toFinset = spmsEndingAt reads₁ gta := by decide
example : intoGTA.Nodup ∧ intoGTA.Pairwise fun p q => q.2 ≤ p.2 := by decide

-- The classification: the first SPM is irreducible; `⟨ACG, GTA, 1⟩` is transitive, as `C` is a
-- suffix of `AC`; `⟨TTG, GTA, 1⟩` is irreducible, as no stored left context is a suffix of `TT`.
example : IsIrreducibleSPM (reads₁ : Set (List (Fin 4))) cgt gta 2 :=
  ((transitiveSPM_leftContext free₁).2.2 gta intoGTA (by decide) (listing (by decide))
    (by decide)).1 (cgt, 2) _ rfl

example : IsTransitiveSPM (reads₁ : Set (List (Fin 4))) acg gta 1 :=
  (((transitiveSPM_leftContext free₁).2.2 gta intoGTA (by decide) (listing (by decide))
    (by decide)).2 [(cgt, 2)] (acg, 1) [(ttg, 1)] rfl (by simp)).2
    ⟨(cgt, 2), by simp, by decide, by decide⟩

example : ¬IsTransitiveSPM (reads₁ : Set (List (Fin 4))) ttg gta 1 := by
  rw [((transitiveSPM_leftContext free₁).2.2 gta intoGTA (by decide) (listing (by decide))
    (by decide)).2 [(cgt, 2), (acg, 1)] (ttg, 1) [] rfl (by simp)]
  decide

-- With the tie in the other order, `⟨TTG, GTA, 1⟩` comes first among the two and `⟨ACG, GTA, 1⟩`
-- is still transitive.
example : IsTransitiveSPM (reads₁ : Set (List (Fin 4))) acg gta 1 :=
  (((transitiveSPM_leftContext free₁).2.2 gta intoGTA' (by decide) (listing (by decide))
    (by decide)).2 [(cgt, 2), (ttg, 1)] (acg, 1) [] rfl (by simp)).2
    ⟨(cgt, 2), by simp, by decide, by decide⟩

example : ¬IsTransitiveSPM (reads₁ : Set (List (Fin 4))) ttg gta 1 := by
  rw [((transitiveSPM_leftContext free₁).2.2 gta intoGTA' (by decide) (listing (by decide))
    (by decide)).2 [(cgt, 2)] (ttg, 1) [(acg, 1)] rfl (by simp)]
  decide

-- `exists_sorted` on the finite read set.
example : ∃ L : List (List (Fin 4) × ℕ), L.Nodup ∧
    (∀ p, p ∈ L ↔ IsSPM (reads₁ : Set (List (Fin 4))) p.1 gta p.2) ∧
      L.Pairwise fun p q => q.2 ≤ p.2 :=
  exists_sorted reads₁.finite_toSet gta

/-- `GACA`. -/
def gaca : List (Fin 4) := [2, 0, 1, 0]

/-- `ACAC`, which overlaps itself. -/
def acac : List (Fin 4) := [0, 1, 0, 1]

/-- The read set `{GACA, ACAC}`. -/
def reads₂ : Finset (List (Fin 4)) := {gaca, acac}

theorem free₂ : ∀ r ∈ (reads₂ : Set (List (Fin 4))), ∀ s ∈ (reads₂ : Set (List (Fin 4))),
    r <+: s ∨ r <:+ s → r = s := by
  simpa only [Finset.mem_coe] using (by decide : ∀ r ∈ reads₂, ∀ s ∈ reads₂,
    r <+: s ∨ r <:+ s → r = s)

/-- The SPMs ending at `ACAC`, by decreasing length. -/
def intoACAC : List (List (Fin 4) × ℕ) := [(gaca, 3), (acac, 2), (gaca, 1)]

example : intoACAC.toFinset = spmsEndingAt reads₂ acac := by decide

-- `⟨GACA, ACAC, 1⟩` is transitive through `⟨GACA, ACAC, 3⟩` and the self-overlap
-- `⟨ACAC, ACAC, 2⟩`, as `3 + 2 = 4 + 1`, and only through `ACAC`.
example : IsTransitiveSPM (reads₂ : Set (List (Fin 4))) gaca acac 1 :=
  ⟨by decide, acac, 3, 2, by decide, by decide, rfl⟩
example : IsIrreducibleSPM (reads₂ : Set (List (Fin 4))) acac acac 2 := by decide
example : ¬∃ ℓ < gaca.length, ∃ ℓ' < acac.length, IsSPM (reads₂ : Set (List (Fin 4))) gaca gaca ℓ ∧
    IsSPM (reads₂ : Set (List (Fin 4))) gaca acac ℓ' ∧ ℓ + ℓ' = gaca.length + 1 := by decide

-- The classification finds it: `LC(ACAC, 2) = AC` is a suffix of `LC(GACA, 1) = GAC`, while
-- `LC(GACA, 3) = G` is not.
example : IsTransitiveSPM (reads₂ : Set (List (Fin 4))) gaca acac 1 :=
  (((transitiveSPM_leftContext free₂).2.2 acac intoACAC (by decide) (listing (by decide))
    (by decide)).2 [(gaca, 3), (acac, 2)] (gaca, 1) [] rfl (by simp)).2
    ⟨(acac, 2), by simp, by decide, by decide⟩
example : ¬gaca.rdrop 3 <:+ gaca.rdrop 1 := by decide

/-- `CG`, a prefix of `CGT` and a suffix of `ACG`. -/
def cg : List (Fin 4) := [1, 2]

/-- The read set `{CG, CGT, GTA}`, in which `CG` is a prefix of `CGT`. -/
def reads₃ : Finset (List (Fin 4)) := {cg, cgt, gta}

/-- The read set `{CG, ACG, GTA}`, in which `CG` is a suffix of `ACG`. -/
def reads₄ : Finset (List (Fin 4)) := {cg, acg, gta}

example : cg <+: cgt ∧ cg <:+ acg := by decide

-- Without prefix-freeness: in `reads₃`, the irreducible SPM `⟨CGT, GTA, 2⟩` meets the three
-- conditions of Theorem 1 for `⟨CG, GTA, 1⟩`, which is not transitive.
example : IsIrreducibleSPM (reads₃ : Set (List (Fin 4))) cgt gta 2 ∧ 1 < 2 ∧
    cgt.length - 2 ≤ cg.length - 1 ∧
    cgt.take (cgt.length - 2) =
      (cg.take (cg.length - 1)).drop (cg.length - 1 - (cgt.length - 2)) ∧
    IsIrreducibleSPM (reads₃ : Set (List (Fin 4))) cg gta 1 := by
  decide

-- Without suffix-freeness: in `reads₄`, the first SPM of the list `(CG, 1), (ACG, 1)` of the SPMs
-- ending at `GTA` is irreducible and its left context `C` is a suffix of `LC(ACG, 1) = AC`, but
-- `⟨ACG, GTA, 1⟩` is not transitive.
example : [(cg, 1), (acg, 1)].toFinset = spmsEndingAt reads₄ gta ∧
    IsIrreducibleSPM (reads₄ : Set (List (Fin 4))) cg gta 1 ∧ cg.rdrop 1 <:+ acg.rdrop 1 ∧
    IsIrreducibleSPM (reads₄ : Set (List (Fin 4))) acg gta 1 := by
  decide

end CSLibExtTest.Bioinformatics.Assembly.SuffixPrefixMatch
