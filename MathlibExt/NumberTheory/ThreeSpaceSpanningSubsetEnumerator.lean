/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.SubspaceCount
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.Tactic

namespace MetaMathlibExt
open Module Submodule Finset MathlibExt
noncomputable section
variable (K : Type*) [Field K] [Finite K]
private abbrev V (n : ℕ) := Fin n → K

/-- Number of unordered subsets of size k spanning the full coordinate space. -/
public def spanningSubsetCount (n k : ℕ) : ℕ :=
  Nat.card {s : Finset (Fin n → K) // s.card = k ∧ Submodule.span K (s : Set (Fin n → K)) = ⊤}

private def inSpace {E : Type*} [AddCommGroup E] [Module K E] (U : Submodule K E)
    (n : ℕ) (h : finrank K U = n) [FiniteDimensional K U] : (Fin n → K) ≃ₗ[K] U :=
  (FiniteDimensional.nonempty_linearEquiv_of_finrank_eq (by simpa using h.symm)).some

omit [Finite K] in
private lemma fiber {n k : ℕ} (U : Submodule K (V K n)) :
    Nat.card {s : {s : Finset (V K n) // s.card=k} // span K (s.1 : Set (V K n)) = U} =
      spanningSubsetCount K (finrank K U) k := by
  classical
  let e := inSpace K U _ rfl
  let f := U.subtype.comp e.toLinearMap
  have inj : Function.Injective f := U.injective_subtype.comp e.injective
  let b : (Fin (finrank K U) → K) ↪ V K n := ⟨f,inj⟩
  have fr : LinearMap.range f = U := by simp [f,LinearMap.range_comp,e.range]
  let A := {s : Finset (V K (finrank K U)) // s.card=k ∧ span K (s : Set (V K (finrank K U))) = ⊤}
  let B := {s : {s : Finset (V K n) // s.card=k} // span K (s.1 : Set (V K n)) = U}
  let g (s : A) : B := ⟨⟨s.1.map b,by simpa using s.2.1⟩,by
    rw [Finset.coe_map]; change span K (f '' _) = U
    rw [← Submodule.map_span,s.2.2,Submodule.map_top,fr]⟩
  apply Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩).symm
  · intro s t h; apply Subtype.ext
    exact (Finset.map_injective b) (congrArg (fun z : B ↦ z.1.1) h)
  · rintro ⟨⟨s,hk⟩,hs⟩
    have sub : ∀ x ∈ s, x ∈ Set.range b := by
      intro x hx; change x ∈ LinearMap.range f; rw [fr,← hs]; exact subset_span hx
    let t := s.preimage b b.injective.injOn
    have ht : t.map b=s := by
      ext x; simp only [Finset.mem_map,Finset.mem_preimage,t]; constructor
      · rintro ⟨a,ha,rfl⟩; exact ha
      · intro hx; obtain ⟨a,rfl⟩ := sub x hx; exact ⟨a,hx,rfl⟩
    have hk' : t.card=k := by rw [← hk,← ht,Finset.card_map]
    have hg : span K (t : Set (V K (finrank K U))) = ⊤ := by
      apply (Submodule.map_injective_of_injective inj)
      rw [Submodule.map_top,fr,Submodule.map_span]; change span K (b '' _) = U
      rw [← Finset.coe_map,ht]; exact hs
    exact ⟨⟨t,hk',hg⟩,Subtype.ext (Subtype.ext ht)⟩

private lemma total (n k : ℕ) :
    ((Nat.card K)^n).choose k = ∑ j ∈ Finset.range (n+1),
      gaussBinom (Nat.card K) n j * spanningSubsetCount K j k := by
  classical
  let _ := Fintype.ofFinite K
  let dim (U : Submodule K (V K n)) := finrank K U
  let T := {s : Finset (V K n) // s.card=k}
  let S (s : T) := span K (s.1 : Set (V K n))
  have e := Nat.card_congr (Equiv.sigmaFiberEquiv S)
  have q (U : Submodule K (V K n)) : Nat.card {s : T // S s=U}=spanningSubsetCount K (dim U) k :=
    fiber K U
  rw [Nat.card_sigma] at e; simp only [q] at e
  have sz : Nat.card T = ((Nat.card K)^n).choose k := by
    change Nat.card {s : Finset (Fin n → K) // s.card=k} = _
    simp [Nat.card_eq_fintype_card,Fintype.card_finset_len]
  rw [← sz,← e]
  let U := Submodule K (V K n)
  have hd (u : U) : dim u ∈ range (n+1) := by
    apply mem_range.mpr; apply Nat.lt_succ_of_le; simpa [dim,V] using u.finrank_le
  rw [← Finset.sum_fiberwise_of_maps_to (s := (univ : Finset U)) (t := range (n+1))
    (g := dim) (fun u _ ↦ hd u)]
  apply Finset.sum_congr rfl; intro j _
  rw [sum_congr rfl (g := fun _ ↦ spanningSubsetCount K j k) (fun u hu ↦
    congrArg (fun x ↦ spanningSubsetCount K x k) (mem_filter.mp hu).2),sum_const,nsmul_eq_mul]
  congr 1
  rw [← Nat.card_eq_finsetCard (s := (univ : Finset U).filter (fun u ↦ dim u=j))]
  simpa [dim,V] using Submodule.card_submodule_finrank_eq_gaussBinom K (V K n) j

/-- **The number of k-element spanning subsets in a finite three-dimensional vector space.**
Subsets may include the zero vector. The number of $k$-element subsets of $\mathbb F_q^3$ spanning
it is $\binom{q^3}{k}-(q^2+q+1)\binom{q^2}{k}+q(q^2+q+1)\binom{q}{k}-q^3\binom1k$. The count of
subspaces is taken as known.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Example 8.29 and
formula (38), p. 113, <https://web.archive.org/web/20210407160157id_/http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=113>. The example sets up the span partition and leaves the inversion open; the size-refined dimension-three formula is derived here. -/
public theorem three_space_spanning_subset_enumerator (k : ℕ) :
    let q := Nat.card K
    (spanningSubsetCount K 3 k : ℤ) = ((q^3).choose k : ℤ) -
      (q^2+q+1 : ℤ)*((q^2).choose k : ℤ) + q*(q^2+q+1 : ℤ)*(q.choose k : ℤ) -
      (q:ℤ)^3*((1:ℕ).choose k : ℤ) := by
  dsimp only
  have h0 := congrArg (Nat.cast : ℕ → ℤ) (total K 0 k)
  have h1 := congrArg (Nat.cast : ℕ → ℤ) (total K 1 k)
  have h2 := congrArg (Nat.cast : ℕ → ℤ) (total K 2 k)
  have h3 := congrArg (Nat.cast : ℕ → ℤ) (total K 3 k)
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,gaussBinom,pow_zero,pow_one,
    mul_zero,one_mul,mul_one,add_zero,Nat.cast_add,Nat.cast_mul,Nat.cast_one,
    Nat.cast_pow] at h0 h1 h2 h3
  linear_combination -h3 + ((Nat.card K:ℤ)^2+Nat.card K+1)*h2 -
    (Nat.card K:ℤ)*((Nat.card K:ℤ)^2+Nat.card K+1)*h1+(Nat.card K:ℤ)^3*h0

/-- Primality of the characteristic for the binary count. -/
public instance binarySpanPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- **There are 184 spanning subsets of the binary three-space.**
By size $0,\dots,8$ the counts are $0,0,0,28,63,56,28,8,1$, including subsets which
contain the zero vector.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction*, Example 8.29, p. 113;
the binary specialization is computed here. -/
public theorem binary_three_space_span_counts :
    let L := (List.range 9).map (spanningSubsetCount (ZMod 2) 3)
    L = [0,0,0,28,63,56,28,8,1] ∧ L.sum=184 := by
  have h (k : ℕ) : spanningSubsetCount (ZMod 2) 3 k =
      Int.toNat (((8:ℕ).choose k : ℤ)-7*((4:ℕ).choose k : ℤ)+14*((2:ℕ).choose k : ℤ)-
        8*((1:ℕ).choose k : ℤ)) := by
    have e := three_space_spanning_subset_enumerator (ZMod 2) k
    simp only [Nat.card_zmod] at e; norm_num at e
    exact_mod_cast congrArg Int.toNat e
  dsimp only
  rw [show spanningSubsetCount (ZMod 2) 3 = _ from funext h]
  decide +kernel

end
end MetaMathlibExt
