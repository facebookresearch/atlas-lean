/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Search
public import CSLibExt.Complexity.NPComplete.PartialDigestSupersetDefs
public import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Symmetry

/-!
# Exact turnpike reconstruction on the integer line

Given the number of points and an unordered multiset of distances, return all normalized
point sets realizing exactly those occurrences. The empty and singleton cases both have
empty spectra but different cardinalities. A nonempty solution is translated to have
minimum zero; reflected solutions are retained. No uniqueness assumption enters the search.

Historical reference: S. S. Skiena, W. D. Smith and P. Lemke,
*Reconstructing sets from interpoint distances*, Proceedings of the Sixth Annual Symposium on
Computational Geometry, ACM, 1990, pp. 332–339 (not read; unverified).
-/

public section
namespace Cslib.Algorithms.Lean.Turnpike
open Int.Turnpike Finset
open MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

/-- **Translation-normalized integer coordinates.** A nonempty set contains zero and
has no negative coordinate. The empty set is normalized as well.

Source: normalization convention for exact turnpike reconstruction here. -/
@[expose] def Normalized (P : Finset ℤ) := (P.Nonempty → 0 ∈ P) ∧ ∀ x ∈ P, 0 ≤ x

/-- **The pair spectrum is the existing distance multiset.** Equality here unfolds the
original definition, preserving repeated equal gaps rather than testing support equality.

Source: `PartialDigestSuperset.distances` in the existing partial-digest-superset definitions. -/
theorem spectrum_eq_distances (P : Finset ℤ) : spectrum P = distances P := rfl

private theorem gap_mem {P : Finset ℤ} {a b : ℤ} (ha : a ∈ P) (hb : b ∈ P) (lt : a < b) :
    (b-a).toNat ∈ spectrum P := Multiset.mem_map.mpr ⟨(a,b),by simp [pairs,ha,hb,lt],rfl⟩

/-- **The observed maximum is the actual right endpoint.** For a normalized nonempty
set, every gap is bounded by its greatest coordinate and that coordinate is attained
as a gap from zero, except in the singleton case where both maxima are zero.

Source: diameter identification proved here from the existing integer pair distances. -/
theorem peak_eq_max {P : Finset ℤ} (norm : Normalized P) (ne : P.Nonempty) :
    (peak (distances P) : ℤ) = P.max' ne := by
  let W := P.max' ne; have zero := norm.1 ne; have high : W ∈ P := max'_mem ..
  have nonneg := norm.2 W high
  have bound : peak (distances P) ≤ W.toNat := by
    apply Finset.sup_le; intro d mem
    obtain ⟨⟨a,b⟩,pair,eq⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp mem)
    obtain ⟨hab,lt⟩ := mem_filter.mp pair; obtain ⟨ma,mb⟩ := mem_product.mp hab
    have hi := le_max' P b mb; have lo := norm.2 a ma
    change (b-a).toNat = d at eq; change b ≤ W at hi; change d ≤ W.toNat; omega
  change (peak (distances P) : ℤ) = W
  by_cases pos : 0 < W
  · have member := gap_mem zero high pos; rw [sub_zero,spectrum_eq_distances] at member
    have low := (peak_spec _).1 _ member; omega
  · omega

private def searchMany (k : ℕ) (D : Multiset ℕ) :=
  let W : ℤ := peak D; let S : Finset ℤ := {0,W}; let seed := spectrum S
  if 0 < W ∧ seed ≤ D then complete W k S (D-seed) else ∅

private theorem many_spec (k : ℕ) (D : Multiset ℕ) (P : Finset ℤ) : P ∈ searchMany k D ↔
    Normalized P ∧ P.card = k+2 ∧ spectrum P = D := by
  let W : ℤ := peak D; let S : Finset ℤ := {0,W}
  have lo : 0 ∈ S := by simp [S]
  have hi : W ∈ S := by simp [S]
  have box (pos : 0 < W) : ∀ x ∈ S, 0 ≤ x ∧ x ≤ W := by
    intro x m; simp only [S,mem_insert,mem_singleton] at m; rcases m with rfl|rfl <;> omega
  constructor
  · intro mem; unfold searchMany at mem; dsimp only at mem; split at mem
    next pass =>
      obtain ⟨sub,all,size,eq⟩ := (mem_complete W k S P _ lo hi (box pass.1)).mp mem
      have card : S.card = 2 := by simp [S,show (0:ℤ) ≠ W from ne_of_lt pass.1]
      rw [tsub_add_cancel_of_le pass.2] at eq
      exact ⟨⟨fun _ => sub lo,fun x h => (all x h).1⟩,by omega,eq.symm⟩
    next => simp at mem
  · rintro ⟨norm,size,eq⟩
    have ne : P.Nonempty := card_pos.mp (by omega); have zero := norm.1 ne
    have mx : W = P.max' ne := by simpa [W,← eq,← spectrum_eq_distances] using peak_eq_max norm ne
    have high : W ∈ P := mx ▸ max'_mem P ne
    have all (x) (h : x ∈ P) : 0 ≤ x ∧ x ≤ W := ⟨norm.2 x h,mx ▸ le_max' P x h⟩
    have pos : 0 < W := by
      by_contra! small; have sub : P ⊆ {0} := by intro x h; have := all x h; simp; omega
      have := card_le_card sub; simp only [card_singleton] at this; omega
    have sub : S ⊆ P := insert_subset zero (singleton_subset_iff.mpr high)
    have sum := pending_add sub; rw [eq] at sum
    have paid : spectrum S ≤ D := by rw [← sum]; exact Multiset.le_add_left ..
    have card : S.card = 2 := by simp [S,ne_of_lt pos]
    change P ∈ if 0 < W ∧ spectrum S ≤ D then complete W k S (D-spectrum S) else ∅
    rw [ite_eq_left ⟨pos,paid⟩]; apply (mem_complete W k S P _ lo hi (box pos)).mpr
    exact ⟨sub,all,by omega,(tsub_add_cancel_of_le paid).trans eq.symm⟩

/-- **Enumerate every translation-normalized solution, with no duplicate point sets.**
First reject a nontriangular count for the prescribed cardinality. Seed a nonsingleton
set with zero and the maximum input gap, then try only the two endpoint-anchored
candidates at each step. Extra or missing distance occurrences cannot be ignored.

Source: exact solver developed and proved here using `PartialDigestSuperset.distances`. -/
def reconstruct (n : ℕ) (D : Multiset ℕ) : Finset (Finset ℤ) :=
  if D.card ≠ n.choose 2 then ∅ else match n with
  | 0 => {∅}
  | 1 => {{0}}
  | k+2 => searchMany k D

/-- **Soundness and completeness for the existing unordered pair-distance multiset.**
Membership means exactly the specified number of distinct integer points, translation
normalization and equality with the entire multiset. There may be several members not
related by reflection.

Source: exact reconstruction theorem proved here for `PartialDigestSuperset.distances`. -/
theorem mem_reconstruct (n : ℕ) (D : Multiset ℕ) (P : Finset ℤ) : P ∈ reconstruct n D ↔
    Normalized P ∧ P.card = n ∧ distances P = D := by
  by_cases count : D.card = n.choose 2
  · rw [reconstruct.eq_def,ite_eq_right (not_not_intro count)]
    cases n with
    | zero =>
      have empty : D = 0 := Multiset.card_eq_zero.mp (by simpa using count); subst D
      constructor
      · intro m; obtain rfl := mem_singleton.mp m; simp [Normalized,distances]
      · rintro ⟨_,size,_⟩; simp [card_eq_zero.mp size]
    | succ n =>
      cases n with
      | zero =>
        have empty : D = 0 := Multiset.card_eq_zero.mp (by simpa using count); subst D
        constructor
        · intro m; obtain rfl := mem_singleton.mp m; simp [Normalized,distances]
        · rintro ⟨norm,size,_⟩; obtain ⟨x,rfl⟩ := card_eq_one.mp size
          have eq : (0:ℤ) = x := mem_singleton.mp (norm.1 (singleton_nonempty x)); simp [← eq]
      | succ k => exact many_spec k D P
  · rw [reconstruct.eq_def,ite_eq_left count]; simp only [notMem_empty,false_iff]
    rintro ⟨_,size,eq⟩
    apply count; rw [← eq,← spectrum_eq_distances,card_spectrum,size]

end Cslib.Algorithms.Lean.Turnpike
