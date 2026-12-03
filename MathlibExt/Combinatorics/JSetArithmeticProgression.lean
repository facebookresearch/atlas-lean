/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Finset.Union

/-!
# Progression parameters in J-sets

Test every coordinate of the desired progression simultaneously. Adding one to each
selected difference supplies a positive common shift in the second coordinate.
-/

namespace MetaMathlibExt

@[expose] public section

section
variable {S : Type*} [AddCommSemigroup S]

/-- **J-sets in commutative semigroups.** Let $S$ be a commutative semigroup and let
$\mathbb{N} = \{0, 1, 2, \dots\}$. A set $A \subseteq S$ is a $J$-set when for every finite set
$F$ of sequences $f \colon \mathbb{N} \to S$ there are $a \in S$ and a nonempty finite set
$H \subseteq \mathbb{N}$ such that $a + \sum_{n \in H} f(n) \in A$ for every $f \in F$.

Source: De and Debnath, *Abundance of Arithmetic Progressions in CR-Sets*, INTEGERS
25 (2025), Article A4, Definition 1. -/
def IsJSet (A : Set S) : Prop :=
  ∀ F : Finset (ℕ → S), ∃ a : S, ∃ H : List ℕ, H.Nodup ∧ H ≠ [] ∧
    ∀ f ∈ F, (H.map f).foldl (· + ·) a ∈ A

end

private theorem progression_coe (a d : ℕ+) (i : ℕ) :
    (((· + d)^[i] a : ℕ+) : ℕ) = (a : ℕ) + i * (d : ℕ) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change (((· + d)^[i] a : ℕ+) : ℕ) + (d : ℕ) = _
    rw [ih, Nat.succ_mul, Nat.add_assoc]

-- One extra unit in each selected second coordinate makes the common difference positive.
private def sampleTerm (i : ℕ) (p : ℕ+ × ℕ+) : ℕ+ :=
  ⟨(p.1 : ℕ) + i * ((p.2 : ℕ) + 1), Nat.add_pos_left p.1.property _⟩

private theorem fold_sampleTerm (H : List ℕ) (f : ℕ → ℕ+ × ℕ+) (i : ℕ)
    (u : ℕ+ × ℕ+) (a : ℕ+) (hu : (u.1 : ℕ) + i * (u.2 : ℕ) = (a : ℕ) + i * H.length) :
    (· + ((H.map f).foldl (· + ·) u).2)^[i] ((H.map f).foldl (· + ·) u).1 =
      (H.map fun j ↦ sampleTerm i (f j)).foldl (· + ·) a := by
  induction H generalizing u a with
  | nil =>
    apply Subtype.ext
    change (((· + u.2)^[i] u.1 : ℕ+) : ℕ) = (a : ℕ)
    rw [progression_coe]
    simpa using hu
  | cons j H ih =>
    simp only [List.map_cons, List.foldl_cons]
    apply ih
    change (u.1 : ℕ) + ((f j).1 : ℕ) + i * ((u.2 : ℕ) + ((f j).2 : ℕ)) =
      (a : ℕ) + (((f j).1 : ℕ) + i * (((f j).2 : ℕ) + 1)) + i * H.length
    simp only [List.length_cons, Nat.mul_add, Nat.mul_succ] at hu ⊢
    omega

/-- **Debnath–Goswami theorem on progressions in J-sets.** Let $\mathbb{N}^+$ denote the
positive integers under addition. If $S \subseteq \mathbb{N}^+$ is a $J$-set, then for every
natural number $k$ the set of pairs $(a, d) \in \mathbb{N}^+ \times \mathbb{N}^+$ such that
$a + i d \in S$ for all $i = 0, 1, \dots, k$ is a $J$-set in $\mathbb{N}^+ \times \mathbb{N}^+$.

The paper writes $\mathbb{N}$ for the positive integers and takes $k \ge 1$; the case $k = 0$ is
included.

Source: De and Debnath, *Abundance of Arithmetic Progressions in CR-Sets*, INTEGERS
25 (2025), Article A4, Theorem 2 (`integers-2025-A4-thm-2`). -/
public theorem IsJSet.arithmeticProgressions_pnat {S : Set ℕ+} (hS : IsJSet S) (k : ℕ) :
    IsJSet {p : ℕ+ × ℕ+ | ∀ i ≤ k, (· + p.2)^[i] p.1 ∈ S} := by
  classical
  intro F
  let tests := F.biUnion fun f ↦ (Finset.range (k + 1)).image fun i j ↦ sampleTerm i (f j)
  obtain ⟨a, H, hdistinct, hne, ha⟩ := hS tests
  let d : ℕ+ := ⟨H.length, List.length_pos_iff.mpr hne⟩
  refine ⟨(a, d), H, hdistinct, hne, ?_⟩
  intro f hf i hi
  rw [fold_sampleTerm H f i (a, d) a rfl]
  apply ha
  exact Finset.mem_biUnion.mpr
    ⟨f, hf, Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩⟩

end

end MetaMathlibExt
