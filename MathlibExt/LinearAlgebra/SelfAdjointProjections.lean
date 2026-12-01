/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.CommutingIdempotents
public import MathlibExt.LinearAlgebra.SelfAdjointKernels

/-!
# Fixed vectors of commuting families of self-adjoint projections

Let `V` be a finite-dimensional vector space over a field `K` with an involution, and let
`B` be an anisotropic sesquilinear form on `V` (`B x x = 0` only for `x = 0`). Let
`p i`, `q i` be idempotent endomorphisms that are self-adjoint for `B`, where the `p i`
commute with each other, the `q i` commute with each other, and `p i` commutes with `q j`
whenever `j ≠ i` (`p i` and `q i` need not commute). Then, for a finite set `s` of indices,

`(⨅ i ∈ s, range (p i)) ⊓ (⨆ i ∈ s, range (q i)) ≤ ⨆ i ∈ s, (range (q i) ⊓ ⨅ j ∈ s, range (p j))`.

For averaging projections of subgroups `H i`, `K i` of a finite group acting on a complex
representation, this says `V ^ H ∩ Σ V ^ (K i) = Σ V ^ ⟨H, K i⟩` with `H = ⨆ H i`, the
representation-theoretic step of Carlton's proof of the Atkin-Lehner main lemma. The proof
uses no tensor products. With `A i = p i * (1 - q i) * p i`, a vector `v` of the left side
is killed by the product of the `A i`, hence is a sum of vectors `v i ∈ ker (A i)`.
Applying the product of the `p j` moves each `v i` into
`ker (A i) ⊓ range (p i) = range (p i) ⊓ range (q i)`, and into every `range (p j)`.

## Main statement

* `iInf_range_inf_iSup_range_le_of_anisotropic_of_isIdempotentElem_of_isAdjointPair_of_commute`
  (in `LinearMap`): the commutation premises are that the `p i` commute with each other, the
  `q i` commute with each other, and `p i` commutes with `q j` for `i ≠ j`.

## References

* D. Carlton, *On a Result of Atkin and Lehner*, arXiv:math/9903131, proof of Theorem 1.
* M. Corato Zanarella, *Atkin-Lehner theory* (2018), Theorem 4.6.
-/

@[expose] public section

namespace LinearMap

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]
  {p q : ι → Module.End K V}

-- `A i = p i * (1 - q i) * p i` commute when the families commute across indices.
private theorem commute_compress
    (hpp : ∀ i j, Commute (p i) (p j)) (hqq : ∀ i j, Commute (q i) (q j))
    (hpq : ∀ i j, i ≠ j → Commute (p i) (q j)) (i j : ι) :
    Commute (p i * (1 - q i) * p i) (p j * (1 - q j) * p j) := by
  by_cases hij : i = j
  · subst hij
    exact Commute.refl _
  have hP : Commute (p i) (p j * (1 - q j) * p j) :=
    ((hpp i j).mul_right ((Commute.one_right _).sub_right (hpq i j hij))).mul_right (hpp i j)
  have hQ : Commute (q i) (p j * (1 - q j) * p j) :=
    (((hpq j i (Ne.symm hij)).symm.mul_right
      ((Commute.one_right _).sub_right (hqq i j))).mul_right (hpq j i (Ne.symm hij)).symm)
  exact (hP.mul_left ((Commute.one_left _).sub_left hQ)).mul_left hP

-- The product over a duplicate-free list of the `A i` is `P * Q * P`, with `P` the
-- product of the `p i` and `Q` the product of the `1 - q i`.
private theorem list_prod_compress (hpp : ∀ i j, Commute (p i) (p j))
    (hpq : ∀ i j, i ≠ j → Commute (p i) (q j)) (l : List ι) (hl : l.Nodup) :
    (l.map fun i => p i * (1 - q i) * p i).prod =
      (l.map p).prod * (l.map fun i => 1 - q i).prod * (l.map p).prod := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.nodup_cons] at hl
    have hne : ∀ j ∈ t, i ≠ j := fun j hj h => hl.1 (h ▸ hj)
    have h1 : Commute (p i) (t.map p).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
      exact hpp i j
    have h2 : Commute (p i) (t.map fun j => 1 - q j).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact (Commute.one_right _).sub_right (hpq i j (hne j hj))
    have h3 : Commute (1 - q i) (t.map p).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hb
      exact (Commute.one_left _).sub_left (hpq j i (hne j hj).symm).symm
    simp only [List.map_cons, List.prod_cons, ih hl.2]
    simp only [mul_assoc]
    rw [← mul_assoc (t.map p).prod (1 - q i), ← h3.eq, mul_assoc (1 - q i),
      ← mul_assoc (t.map fun j => 1 - q j).prod (p i), ← h2.eq, mul_assoc (p i),
      ← mul_assoc (t.map p).prod (p i), ← h1.eq, mul_assoc (p i)]

private theorem list_prod_apply_of_fixed (l : List ι) {v : V} (hv : ∀ i ∈ l, p i v = v) :
    (l.map p).prod v = v := by
  induction l with
  | nil => simp
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons, mul_apply_eq_comp,
      ih fun j hj => hv j (List.mem_cons_of_mem _ hj), hv i List.mem_cons_self]

private theorem mul_list_prod_of_mem (hp : ∀ i, IsIdempotentElem (p i))
    (hpp : ∀ i j, Commute (p i) (p j)) (l : List ι) {j : ι} (hj : j ∈ l) :
    p j * (l.map p).prod = (l.map p).prod := by
  induction l with
  | nil => simp at hj
  | cons i t ih =>
    rw [List.map_cons, List.prod_cons]
    by_cases hji : j = i
    · subst hji
      rw [← mul_assoc, (hp j).eq]
    · have hjt : j ∈ t := (List.mem_cons.mp hj).resolve_left hji
      rw [← mul_assoc, (hpp j i).eq, mul_assoc, ih hjt]

-- Fixed vectors of commuting families of self-adjoint projections, over a finite set `s` of
-- indices. The `p i` commute with each other and the `q i` commute with each other; across the
-- families only `Commute (p i) (q j)` for `i ≠ j` is assumed, not for `i = j`.
theorem iInf_range_inf_iSup_range_le_of_anisotropic_of_isIdempotentElem_of_isAdjointPair_of_commute
    [StarRing K]
    {B : V →ₗ[K] V →ₗ⋆[K] K} [FiniteDimensional K V]
    (hB : ∀ x, B x x = 0 → x = 0) (s : Finset ι)
    (hp : ∀ i, IsIdempotentElem (p i)) (hq : ∀ i, IsIdempotentElem (q i))
    (hpB : ∀ i, IsAdjointPair B B (p i) (p i)) (hqB : ∀ i, IsAdjointPair B B (q i) (q i))
    (hpp : ∀ i j, Commute (p i) (p j)) (hqq : ∀ i j, Commute (q i) (q j))
    (hpq : ∀ i j, i ≠ j → Commute (p i) (q j)) :
    (⨅ i ∈ s, range (p i)) ⊓ (⨆ i ∈ s, range (q i)) ≤
      ⨆ i ∈ s, (range (q i) ⊓ ⨅ j ∈ s, range (p j)) := by
  classical
  rintro v ⟨hvp, hvq⟩
  set l := s.toList with hl
  have hmem : ∀ i, i ∈ l ↔ i ∈ s := fun i => Finset.mem_toList
  have hfixp : ∀ i ∈ l, p i v = v := by
    intro i hi
    have : v ∈ range (p i) :=
      (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp hvp i) ((hmem i).mp hi)
    obtain ⟨y, rfl⟩ := this
    rw [← mul_apply_eq_comp, (hp i).eq]
  have hPv : (l.map p).prod v = v := list_prod_apply_of_fixed l hfixp
  -- `v` is killed by the product of the `1 - q i`.
  have hQv : (l.map fun i => 1 - q i).prod v = 0 := by
    have hsup : (⨆ i ∈ l, range (q i)) = ⨆ i ∈ s, range (q i) := by
      simp only [hmem]
    rw [← mem_ker, ker_list_prod_one_sub_eq_iSup_range_of_isIdempotentElem_of_commute l q
      (fun i _ => hq i) (fun i _ j _ => hqq i j), hsup]
    exact hvq
  set A : ι → Module.End K V := fun i => p i * (1 - q i) * p i with hA
  have hAv : v ∈ ker (l.map A).prod := by
    rw [mem_ker, hA, list_prod_compress hpp hpq l (Finset.nodup_toList s),
      mul_apply_eq_comp, mul_apply_eq_comp, hPv, hQv, map_zero]
  have hker := ker_list_prod_le_iSup_ker_of_anisotropic_of_isAdjointPair_of_commute hB l A
    (fun i => isAdjointPair_mul_one_sub_mul (hpB i) (hqB i))
    (commute_compress hpp hqq hpq) hAv
  -- Apply `P = ∏ p j` to the decomposition of `v` along the kernels of the `A i`.
  set P := (l.map p).prod with hPdef
  have hPA : ∀ i, Commute P (A i) := by
    intro i
    apply Commute.list_prod_left
    intro b hb
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hb
    by_cases hji : j = i
    · subst hji
      change p j * (p j * (1 - q j) * p j) = p j * (1 - q j) * p j * p j
      calc p j * (p j * (1 - q j) * p j) = p j * p j * (1 - q j) * p j := by
            simp only [mul_assoc]
        _ = p j * (1 - q j) * (p j * p j) := by rw [(hp j).eq]
        _ = p j * (1 - q j) * p j * p j := by simp only [mul_assoc]
    · exact ((hpp j i).mul_right ((Commute.one_right _).sub_right (hpq j i hji))).mul_right
        (hpp j i)
  have hstep : (⨆ i ∈ l, ker (A i)) ≤
      Submodule.comap P (⨆ i ∈ s, (range (q i) ⊓ ⨅ j ∈ s, range (p j))) := by
    refine iSup₂_le fun i hi => ?_
    intro x hx
    rw [Submodule.mem_comap]
    have hPx_ker : P x ∈ ker (A i) := by
      rw [mem_ker, ← mul_apply_eq_comp, ← (hPA i).eq, mul_apply_eq_comp, mem_ker.mp hx,
        map_zero]
    have hPx_range : ∀ j ∈ s, P x ∈ range (p j) := by
      intro j hj
      refine ⟨P x, ?_⟩
      rw [← mul_apply_eq_comp, hPdef, mul_list_prod_of_mem hp hpp l ((hmem j).mpr hj)]
    have hq' : P x ∈ range (q i) :=
      ((ker_mul_one_sub_mul_inf_range_eq_of_anisotropic_of_isIdempotentElem_of_isAdjointPair hB
          (hp i) (hq i) (hpB i) (hqB i)).le ⟨hPx_ker, hPx_range i ((hmem i).mp hi)⟩).2
    refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem ((hmem i).mp hi)
      (Submodule.mem_inf.mpr ⟨hq', ?_⟩))
    exact (Submodule.mem_iInf _).mpr fun j => (Submodule.mem_iInf _).mpr fun hj =>
      hPx_range j hj
  have := hstep hker
  rwa [Submodule.mem_comap, hPv] at this

end LinearMap
