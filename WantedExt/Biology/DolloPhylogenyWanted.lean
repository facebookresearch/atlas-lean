/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.Phylogenetics.Splits
public import Mathlib.Data.Fintype.Sum

/-! # Dollo phylogenies and extended perfect-phylogeny matrices -/

@[expose] public section

namespace WantedExt.Biology.DolloPhylogenyWanted

open Cslib.Bioinformatics.Phylogenetics.Splits
open scoped BigOperators

/-- Agreement with every observed binary entry; `none` is missing. -/
def Completes {C J : Type} (M : C → J → Option Bool) (F : C → J → Bool) : Prop :=
  ∀ c j b, M c j = some b → F c j = b

/-- One gain column (`none`) and `k` loss columns (`some l`) per mutation. -/
abbrev ExtendedColumn (m k : ℕ) := Fin m × Option (Fin k)

/-- Observed ones fix a gain and no losses; zero and missing entries impose no fixed bits. -/
def extendedMatrix {n m : ℕ} (k : ℕ) (M : Fin n → Fin m → Option Bool) :
    Fin n → ExtendedColumn m k → Option Bool :=
  fun c j => match M c j.1 with
    | some true => some j.2.isNone
    | _ => none

/-- Integer encoding of a binary state, so subtraction cannot truncate. -/
def bit (b : Bool) : ℤ := b.toNat

/-- The total number of loss events on the path to a cell in the extended encoding. -/
def lossCount {n m k : ℕ} (E : Fin n → ExtendedColumn m k → Bool)
    (c : Fin n) (j : Fin m) : ℤ :=
  ∑ l : Fin k, bit (E c (j, some l))

/-- Known genotypes are reconstructed exactly; missing genotypes remain nonnegative. -/
def ReconstructionConstraints {n m k : ℕ} (M : Fin n → Fin m → Option Bool)
    (E : Fin n → ExtendedColumn m k → Bool) : Prop :=
  (∀ c j b, M c j = some b → bit (E c (j, none)) - lossCount E c j = bit b) ∧
    (∀ c j, M c j = none → lossCount E c j ≤ bit (E c (j, none)))

/-- `v` lies on the unique path from the root to `w` in a tree. -/
def OnRootPath {v : ℕ} (G : SimpleGraph (Fin v)) (root x y : Fin v) : Prop :=
  G.dist root x + G.dist x y = G.dist root y

/-- A finite rooted mutation-event tree displaying the sampled cell genotypes.
Gains are unique vertices; losses occur strictly after their gain and never twice on a path.
Cells label distinct leaves. Unsampled branches are allowed, including gains invisible in every
sampled cell; vertices may carry several mutations, or no mutation. -/
def IsDolloPhylogeny {n m v : ℕ} (k : ℕ) (G : SimpleGraph (Fin v)) (root : Fin v)
    (cell : Fin n → Fin v) (gain : Fin m → Fin v) (loss : Fin m → Finset (Fin v))
    (F : Fin n → Fin m → Bool) : Prop :=
  G.IsTree ∧ Function.Injective cell ∧
    (∀ c, cell c ≠ root ∧ ∃! w, G.Adj (cell c) w) ∧
    (∀ j, gain j ≠ root ∧ (loss j).card ≤ k ∧
      (∀ x ∈ loss j, gain j ≠ x ∧ OnRootPath G root (gain j) x) ∧
      (∀ x ∈ loss j, ∀ y ∈ loss j, x ≠ y → ¬ OnRootPath G root x y)) ∧
    (∀ c j, F c j = true ↔ OnRootPath G root (gain j) (cell c) ∧
      ∀ x ∈ loss j, ¬ OnRootPath G root x (cell c))

/-- A completion displayed by a Dollo(`k`) tree: one acquisition and at most `k` losses. -/
def DolloCompletion {n m : ℕ} (k : ℕ) (M : Fin n → Fin m → Option Bool) : Prop :=
  ∃ F : Fin n → Fin m → Bool, Completes M F ∧
    ∃ v : ℕ, ∃ G : SimpleGraph (Fin v), ∃ root : Fin v,
      ∃ cell : Fin n → Fin v, ∃ gain : Fin m → Fin v, ∃ loss : Fin m → Finset (Fin v),
        IsDolloPhylogeny k G root cell gain loss F

/-- Two identical ancestral-zero rows make the unrooted criterion applicable even with no cells.
Rooting at either ancestral leaf recovers the ancestral-zero perfect-phylogeny convention. -/
def ancestralRows {n : ℕ} {J : Type} (E : Fin n → J → Bool) :
    Fin n ⊕ Bool → J → Bool :=
  fun c j => match c with
    | .inl c => E c j
    | .inr _ => false

/-- The three conflicting patterns for rooted ancestral-zero characters. -/
def ThreeGametes {n : ℕ} {J : Type} (E : Fin n → J → Bool) (p q : J) : Prop :=
  (∃ c, E c p = false ∧ E c q = true) ∧
    (∃ c, E c p = true ∧ E c q = false) ∧
      (∃ c, E c p = true ∧ E c q = true)

/-- Adding ancestral-zero rows converts the three-gamete conflict into four gametes. -/
theorem fourGametes_ancestralRows_iff {n : ℕ} {J : Type}
    (E : Fin n → J → Bool) (p q : J) :
    FourGametes (ancestralRows E · p) (ancestralRows E · q) ↔ ThreeGametes E p q := by
  constructor
  · intro h
    have extract (b d : Bool) (hbd : b = true ∨ d = true)
        (h : ∃ c, ancestralRows E c p = b ∧ ancestralRows E c q = d) :
        ∃ c, E c p = b ∧ E c q = d := by
      obtain ⟨c, hc⟩ := h
      cases c with
      | inl c => exact ⟨c, hc⟩
      | inr c => simp [ancestralRows] at hc; rcases hbd with hb | hd <;> simp_all
    exact ⟨extract false true (Or.inr rfl) (h false true),
      extract true false (Or.inl rfl) (h true false),
      extract true true (Or.inl rfl) (h true true)⟩
  · rintro ⟨h01, h10, h11⟩ b d
    cases b <;> cases d
    · exact ⟨Sum.inr false, rfl, rfl⟩
    · obtain ⟨c, hc⟩ := h01; exact ⟨Sum.inl c, hc⟩
    · obtain ⟨c, hc⟩ := h10; exact ⟨Sum.inl c, hc⟩
    · obtain ⟨c, hc⟩ := h11; exact ⟨Sum.inl c, hc⟩

/-- The supplied unrooted perfect-phylogeny predicate gives exactly the rooted conflict test. -/
theorem exists_perfectPhylogeny_ancestralRows_iff {n : ℕ} {J : Type}
    (E : Fin n → J → Bool) :
    (∃ T, IsPerfectPhylogeny T (ancestralRows E)) ↔ ∀ p q, ¬ ThreeGametes E p q := by
  rw [exists_perfectPhylogeny_iff (by
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool]
    exact Nat.lt_add_left n (by decide))]
  simp only [fourGametes_ancestralRows_iff]

/-- **Dollo(`k`) reduces to perfect phylogeny on the extended matrix.** A partially observed
binary matrix on finitely many cells and mutations has a Dollo(`k`) completion if and only if
its extended matrix has a perfect-phylogeny completion satisfying exact integer reconstruction
at known entries and gain at least total losses at missing entries. Observed ones fix the gain
to one and every loss to zero; observed zeroes and missing entries leave all extended bits free.

Perfect phylogeny uses the prerequisite's unrooted predicate after adjoining two ancestral-zero
rows. The proved three-gamete bridge explains the rooted convention and avoids a restriction on
the number of sampled cells. Constant columns and distinct cells with equal genotypes are allowed;
unsampled branches permit the unique acquisition of mutations absent from all sampled cells.
The natural parameter includes `k = 0` (perfect phylogeny) and `k = 1` (persistent phylogeny).

Source: S. Ciccolella et al., "gpps: an ILP-based approach for inferring cancer progression with
mutation losses from single cell data", BMC Bioinformatics 21(Suppl 1) (2020), 413,
Methods, Proposition 1, https://doi.org/10.1186/s12859-020-03736-7.
The subsequent sequencing-noise likelihood and ILP formulation is context for this reduction. -/
public theorem_wanted dolloCompletion_iff_extendedPerfectPhylogeny (n m k : ℕ)
    (M : Fin n → Fin m → Option Bool) :
    DolloCompletion k M ↔
      ∃ E : Fin n → ExtendedColumn m k → Bool,
        Completes (extendedMatrix k M) E ∧ ReconstructionConstraints M E ∧
          ∃ T, IsPerfectPhylogeny T (ancestralRows E)

end WantedExt.Biology.DolloPhylogenyWanted
