/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.AdelicLatticeDescent

open MathlibExt.NumberTheory IsDedekindDomain NumberField

namespace AdelicLatticeDescentTest

private abbrev A := FiniteAdeleRing (𝓞 ℚ) ℚ

private noncomputable abbrev f (n : ℕ) : (Fin n → ℚ) →+ (Fin n → A) :=
  AddMonoidHom.pi (fun i ↦ (algebraMap ℚ _).toAddMonoidHom.comp (Pi.evalAddMonoidHom _ i))

private def c (q : ℚ) : Fin 1 → ℚ := fun _ ↦ q

-- `(3/2)ℤ` and `2ℤ` in rank one.
private def L : AddSubgroup (Fin 1 → ℚ) := AddSubgroup.zmultiples (c (3 / 2))
private def M : AddSubgroup (Fin 1 → ℚ) := AddSubgroup.zmultiples (c 2)

private lemma mem_zmultiples_c (q x : ℚ) (hx : Fin 1 → ℚ) (h : hx = c x) :
    hx ∈ AddSubgroup.zmultiples (c q) ↔ ∃ k : ℤ, k * q = x := by
  subst h
  simp only [AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨k, by simpa [c] using congrFun hk 0⟩
  · rintro ⟨k, hk⟩; exact ⟨k, funext fun _ ↦ by simp [c, hk]⟩

private lemma eq_c (x : Fin 1 → ℚ) : x = c (x 0) := funext fun i ↦ by fin_cases i; rfl

-- Fullness goes through `isFullRationalLattice_iff`: `zmultiples (c q)` is the `ℤ`-span of
-- one vector, which spans `ℚ¹` over `ℚ`.
private lemma full_zmultiples (q : ℚ) (hq : q ≠ 0) :
    IsFullRationalLattice (AddSubgroup.zmultiples (c q)) := by
  have h : (AddSubgroup.zmultiples (c q)).toIntSubmodule = Submodule.span ℤ {c q} := by
    apply Submodule.toAddSubgroup_injective
    rw [Submodule.span_singleton_toAddSubgroup_eq_zmultiples]; rfl
  rw [isFullRationalLattice_iff, h]
  have : Submodule.IsLattice ℚ (Submodule.span ℤ {c q}) :=
    (Submodule.IsLattice.iff_fg ℚ).mpr (Submodule.fg_span_singleton _)
  refine ⟨?_⟩
  rw [Submodule.span_span_of_tower, eq_top_iff]
  intro x _
  rw [Submodule.mem_span_singleton]
  exact ⟨x 0 / q, by rw [eq_c x]; funext i; simp [c, hq]⟩

private lemma fullL : IsFullRationalLattice L := full_zmultiples _ (by norm_num)
private lemma fullM : IsFullRationalLattice M := full_zmultiples _ (by norm_num)

-- The predicate agrees with Mathlib's full lattices.
example : Submodule.IsFullLattice ℚ L.toIntSubmodule := (isFullRationalLattice_iff L).mp fullL

-- `(3/2)ℤ` extends to a compact open subgroup and is recovered from it.
example : ∃ H : AddSubgroup (Fin 1 → A),
    IsCompact (H : Set (Fin 1 → A)) ∧ IsOpen (H : Set (Fin 1 → A)) ∧
      H = (Submodule.span integralFiniteAdeles (f 1 '' (L : Set _))).toAddSubgroup ∧
      H.comap (f 1) = L := by
  obtain ⟨e, he1, he2, -⟩ := adelic_lattice_descent 1
  refine ⟨(e ⟨L, fullL⟩).val, (e ⟨L, fullL⟩).prop.1, (e ⟨L, fullL⟩).prop.2,
    he1 ⟨L, fullL⟩, ?_⟩
  rw [← he2, e.symm_apply_apply]

-- `(3/2)ℤ ∩ 2ℤ = 6ℤ`, and the intersection extends to `6 ℤ̂`.
private lemma inter : L ⊓ M = AddSubgroup.zmultiples (c 6) := by
  ext x
  rw [AddSubgroup.mem_inf, eq_c x, L, M, mem_zmultiples_c _ _ _ rfl, mem_zmultiples_c _ _ _ rfl,
    mem_zmultiples_c _ _ _ rfl]
  constructor
  · rintro ⟨⟨k, hk⟩, ⟨m, hm⟩⟩
    have h : (3 * k : ℚ) = 4 * m := by linarith
    have h' : 3 * k = 4 * m := by exact_mod_cast h
    obtain ⟨j, rfl⟩ : ∃ j, k = 4 * j := ⟨k / 4, by omega⟩
    exact ⟨j, by rw [← hk]; push_cast; ring⟩
  · rintro ⟨j, hj⟩
    exact ⟨⟨4 * j, by rw [← hj]; push_cast; ring⟩, ⟨3 * j, by rw [← hj]; push_cast; ring⟩⟩

private lemma span_zmultiples (v : Fin 1 → ℚ) :
    Submodule.span integralFiniteAdeles (f 1 '' (AddSubgroup.zmultiples v : Set _)) =
      Submodule.span integralFiniteAdeles {f 1 v} := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, ⟨k, rfl⟩, rfl⟩
    rw [map_zsmul]
    exact (Submodule.span integralFiniteAdeles {f 1 v}).toAddSubgroup.zsmul_mem
      (Submodule.subset_span rfl) k
  · rw [Submodule.span_le, Set.singleton_subset_iff]
    exact Submodule.subset_span ⟨v, AddSubgroup.mem_zmultiples v, rfl⟩

example : ∃ P : AddSubgroup (Fin 1 → A),
    P = (Submodule.span integralFiniteAdeles {f 1 (c 6)}).toAddSubgroup ∧
      ∃ H J : AddSubgroup (Fin 1 → A), H.comap (f 1) = L ∧ J.comap (f 1) = M ∧ P = H ⊓ J := by
  obtain ⟨e, he1, he2, he3⟩ := adelic_lattice_descent 1
  obtain ⟨P, hP, heP⟩ := he3 ⟨L, fullL⟩ ⟨M, fullM⟩
  refine ⟨(e P).val, ?_, (e ⟨L, fullL⟩).val, (e ⟨M, fullM⟩).val, ?_, ?_, heP⟩
  · rw [he1, hP, inter, span_zmultiples]
  · rw [← he2, e.symm_apply_apply]
  · rw [← he2, e.symm_apply_apply]

-- Rank zero: the only subgroup is full and extends to the whole (zero) space.
example : ∃ h : IsFullRationalLattice (⊤ : AddSubgroup (Fin 0 → ℚ)),
    ∀ e : {L : AddSubgroup (Fin 0 → ℚ) // IsFullRationalLattice L} ≃o
        {H : AddSubgroup (Fin 0 → A) //
          IsCompact (H : Set (Fin 0 → A)) ∧ IsOpen (H : Set (Fin 0 → A))},
      (e ⟨⊤, h⟩).val = ⊤ := by
  have h : IsFullRationalLattice (⊤ : AddSubgroup (Fin 0 → ℚ)) := by
    rw [isFullRationalLattice_iff]
    have : Submodule.IsLattice ℚ (⊤ : AddSubgroup (Fin 0 → ℚ)).toIntSubmodule :=
      (Submodule.IsLattice.iff_fg ℚ).mpr ⟨∅, by
        ext x; rw [Subsingleton.elim x 0]; simp only [zero_mem]⟩
    exact ⟨by rw [eq_top_iff]; intro x _; rw [Subsingleton.elim x 0]; exact zero_mem _⟩
  refine ⟨h, fun e ↦ ?_⟩
  rw [eq_top_iff]
  intro x _
  rw [Subsingleton.elim x 0]
  exact zero_mem _

end AdelicLatticeDescentTest
