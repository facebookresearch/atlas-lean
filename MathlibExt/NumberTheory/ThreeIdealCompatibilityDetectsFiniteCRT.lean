/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Operations
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Abel
import Mathlib.Tactic.LinearCombination

/-! # Compatible congruences for arbitrary ideals -/

namespace MetaMathlibExt

private lemma glueTwo {R : Type*} [CommRing R] {I J : Ideal R} {a b : R}
    (h : a - b ∈ I ⊔ J) : ∃ x, x - a ∈ I ∧ x - b ∈ J := by
  obtain ⟨i,hi,j,hj,e⟩ := Submodule.mem_sup.mp h
  exact ⟨a-i,by simpa using I.neg_mem hi,by rwa [show a-i-b=j by linear_combination -e]⟩

private lemma distInf {R ι : Type*} [CommRing R] (I : Ideal R) (s : Finset ι) (J : ι → Ideal R)
    (h : ∀ A B C : Ideal R, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C)) :
    I ⊔ s.inf J = s.inf (fun j ↦ I ⊔ J j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.inf_insert, h, ih]

private lemma patch {R ι : Type*} [CommRing R] (s : Finset ι) (I : ι → Ideal R) (a : ι → R)
    (h : ∀ A B C : Ideal R, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C))
    (compat : ∀ i j, a i - a j ∈ I i ⊔ I j) : ∃ x, ∀ i ∈ s, x - a i ∈ I i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    obtain ⟨y,hy⟩ := ih
    have mem : a i - y ∈ I i ⊔ s.inf I := by
      rw [distInf _ _ _ h, Submodule.mem_finsetInf]; intro j hj
      have neg := (I j).neg_mem (hy j hj)
      have H := (I i ⊔ I j).add_mem (compat i j) ((show I j ≤ I i ⊔ I j from le_sup_right) neg)
      convert H using 1; abel
    obtain ⟨x,hx,hy'⟩ := glueTwo mem
    refine ⟨x,?_⟩; intro j hj; rcases Finset.mem_insert.mp hj with rfl | hj
    · exact hx
    · have H := (I j).add_mem (Submodule.mem_finsetInf.mp hy' j hj) (hy j hj)
      convert H using 1; abel

/-- **Compatibility for triples of ideals detects the finite elementwise Chinese remainder law.**
In a commutative ring, residues specified modulo finitely many ideals can be patched whenever
each pair agrees modulo the sum of its two ideals if and only if triples can always be patched.
This is also equivalent to sums of ideals distributing over intersections of two ideals.

Source: P. L. Clark, [*Commutative Algebra*](https://web.archive.org/web/20210107203100id_/http://math.uga.edu/~pete/integral2015.pdf),
Chapter 21, Theorem 21.6(i)–(iii), pp. 347–348. -/
public theorem three_ideal_compatibility_detects_finite_crt (R : Type*) [CommRing R] :
    let glues (n : ℕ) := ∀ (I : Fin n → Ideal R) (a : Fin n → R),
      (∀ i j, a i - a j ∈ I i ⊔ I j) → ∃ x, ∀ i, x - a i ∈ I i
    ((∀ n, glues n) ↔ glues 3) ∧ (glues 3 ↔
      ∀ A B C : Ideal R, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C)) := by
  dsimp only
  have D (tr : ∀ (I : Fin 3 → Ideal R) (a : Fin 3 → R),
      (∀ i j, a i - a j ∈ I i ⊔ I j) → ∃ x, ∀ i, x - a i ∈ I i) (A B C : Ideal R) :
      A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C) := by
    apply le_antisymm (le_inf (sup_le_sup_left inf_le_left A) (sup_le_sup_left inf_le_right A))
    intro t ht; obtain ⟨hb,hc⟩ := ht
    obtain ⟨x,hx⟩ := tr ![A,B,C] ![0,t,t] (by
      have H₁ : t ∈ A ⊔ B := hb
      have H₂ : t ∈ A ⊔ C := hc
      intro i j; fin_cases i <;> fin_cases j <;> simp [sup_comm, H₁, H₂] at *)
    have h0 : x ∈ A := by simpa using hx 0
    have h1 : x - t ∈ B := hx 1
    have h2 : x - t ∈ C := hx 2
    exact Submodule.mem_sup.mpr ⟨x,h0,-(x-t),(B ⊓ C).neg_mem ⟨h1,h2⟩,by abel⟩
  have F (h : ∀ A B C : Ideal R, A ⊔ (B ⊓ C) = (A ⊔ B) ⊓ (A ⊔ C)) (n : ℕ)
      (I : Fin n → Ideal R) (a : Fin n → R) (hc : ∀ i j, a i - a j ∈ I i ⊔ I j) :
      ∃ x, ∀ i, x - a i ∈ I i := by simpa using patch Finset.univ I a h hc
  exact ⟨⟨fun h ↦ h 3,fun h ↦ F (D h)⟩,⟨D,fun h ↦ F h 3⟩⟩

end MetaMathlibExt
