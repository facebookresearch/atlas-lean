/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Ideal.Operations

/-!
# Pairwise coprime factorisations are determined by their radicals

If `∏ i, C i = ∏ i, D i` for two finite families of ideals with
`radical (C i) = radical (D i)` for every `i` and the `D i` pairwise coprime, then `C = D`.
The `C i` are also pairwise coprime, since coprimality is detected by radicals.

For fixed `i`, the ideals `C j` with `j ≠ i` are coprime to `D i`,
so `∏ j ≠ i, C j` and `D i` are comaximal, and `C i * ∏ j ≠ i, C j ≤ D i` forces
`C i ≤ D i`; symmetrically `D i ≤ C i`.

## Main results

* `Ideal.eq_of_prod_eq_of_radical_eq`
-/

@[expose] public section

namespace Ideal

/-- Two finite families of ideals with the same product and the same radicals termwise are equal
if the second family is pairwise coprime. -/
theorem eq_of_prod_eq_of_radical_eq {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι]
    (C D : ι → Ideal R)
    (hD_coprime : Pairwise fun i j => D i ⊔ D j = ⊤)
    (hprod : ∏ i : ι, C i = ∏ i : ι, D i)
    (hrad : ∀ i, (C i).radical = (D i).radical) :
    C = D := by
  classical
  have hC_coprime : Pairwise fun i j => C i ⊔ C j = ⊤ := by
    intro i j hij
    apply Ideal.radical_eq_top.mp
    calc
      (C i ⊔ C j).radical = ((C i).radical ⊔ (C j).radical).radical := Ideal.radical_sup _ _
      _ = (D i ⊔ D j).radical := by rw [hrad i, hrad j, ← Ideal.radical_sup]
      _ = ⊤ := Ideal.radical_eq_top.mpr (hD_coprime hij)
  funext i
  apply le_antisymm
  · have hCD : ∀ j, j ≠ i → C j ⊔ D i = ⊤ := by
      intro j hji
      have h1 : (D j).radical ⊔ (D i).radical = ⊤ := by
        have h := sup_le_sup (Ideal.le_radical (I := D j)) (Ideal.le_radical (I := D i))
        rw [hD_coprime hji] at h
        exact top_le_iff.mp h
      have h2 : (C j).radical ⊔ (D i).radical = ⊤ := by
        rw [hrad j]; exact h1
      have h3 : (C j ⊔ D i).radical = ⊤ := by
        rw [Ideal.radical_sup, h2]
        exact Ideal.radical_top R
      exact Ideal.radical_eq_top.mp h3
    have hPD : (∏ j ∈ Finset.univ.erase i, C j) ⊔ D i = ⊤ :=
      Ideal.prod_sup_eq_top (fun j hj => hCD j (Finset.ne_of_mem_erase hj))
    have hprod_eq : C i * (∏ j ∈ Finset.univ.erase i, C j) = ∏ j : ι, C j :=
      (Finset.mul_prod_erase Finset.univ C (Finset.mem_univ i))
    have hle : ∏ j : ι, D j ≤ D i :=
      (Ideal.prod_le_inf).trans (Finset.inf_le (Finset.mem_univ i))
    have hCP : C i * (∏ j ∈ Finset.univ.erase i, C j) ≤ D i := by
      rw [hprod_eq, hprod]; exact hle
    intro x hx
    have h1 : (1 : R) ∈ (∏ j ∈ Finset.univ.erase i, C j) ⊔ D i :=
      hPD ▸ Submodule.mem_top
    obtain ⟨p, hp, d, hd, hpd⟩ := Submodule.mem_sup.mp h1
    have hx_eq : x = x * p + x * d := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * (p + d) := by rw [hpd]
        _ = x * p + x * d := mul_add x p d
    rw [hx_eq]
    apply (D i).add_mem
    · exact hCP (Ideal.mul_mem_mul hx hp)
    · exact (D i).mul_mem_left x hd
  · have hDC : ∀ j, j ≠ i → D j ⊔ C i = ⊤ := by
      intro j hji
      have h1 : (C j).radical ⊔ (C i).radical = ⊤ := by
        have h := sup_le_sup (Ideal.le_radical (I := C j)) (Ideal.le_radical (I := C i))
        rw [hC_coprime hji] at h
        exact top_le_iff.mp h
      have h2 : (D j).radical ⊔ (C i).radical = ⊤ := by
        rw [← hrad j]; exact h1
      have h3 : (D j ⊔ C i).radical = ⊤ := by
        rw [Ideal.radical_sup, h2]
        exact Ideal.radical_top R
      exact Ideal.radical_eq_top.mp h3
    have hPC : (∏ j ∈ Finset.univ.erase i, D j) ⊔ C i = ⊤ :=
      Ideal.prod_sup_eq_top (fun j hj => hDC j (Finset.ne_of_mem_erase hj))
    have hprod_eq : D i * (∏ j ∈ Finset.univ.erase i, D j) = ∏ j : ι, D j :=
      (Finset.mul_prod_erase Finset.univ D (Finset.mem_univ i))
    have hle : ∏ j : ι, C j ≤ C i :=
      (Ideal.prod_le_inf).trans (Finset.inf_le (Finset.mem_univ i))
    have hDP : D i * (∏ j ∈ Finset.univ.erase i, D j) ≤ C i := by
      rw [hprod_eq, ← hprod]; exact hle
    intro x hx
    have h1 : (1 : R) ∈ (∏ j ∈ Finset.univ.erase i, D j) ⊔ C i :=
      hPC ▸ Submodule.mem_top
    obtain ⟨p, hp, c, hc, hpc⟩ := Submodule.mem_sup.mp h1
    have hx_eq : x = x * p + x * c := by
      calc x = x * 1 := (mul_one x).symm
        _ = x * (p + c) := by rw [hpc]
        _ = x * p + x * c := mul_add x p c
    rw [hx_eq]
    apply (C i).add_mem
    · exact hDP (Ideal.mul_mem_mul hx hp)
    · exact (C i).mul_mem_left x hc

end Ideal
