/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.Artinian.Module

/-! # Clifford's theorem on semisimplicity of restriction -/

@[expose] public section

open scoped MonoidAlgebra

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) (N : Subgroup G) [N.Normal]

-- Normality makes the image of an N-subrepresentation under `ρ g` stable under N.
private def normalTranslate (g : G) (P : Subrepresentation (ρ.comp N.subtype)) :
    Subrepresentation (ρ.comp N.subtype) where
  toSubmodule := P.toSubmodule.map (ρ g)
  apply_mem_toSubmodule n := by
    rintro _ ⟨v, hv, rfl⟩
    let n' : N := ⟨g⁻¹ * (n : G) * g, by
      simpa only [inv_inv] using Subgroup.Normal.conj_mem (n : G) n.property g⁻¹⟩
    refine ⟨ρ n' v, P.apply_mem_toSubmodule n' hv, ?_⟩
    change ρ g (ρ (g⁻¹ * (n : G) * g) v) = ρ n (ρ g v)
    simp only [← mul_apply_eq_comp, ← map_mul, ← mul_assoc, mul_inv_cancel, one_mul]

private theorem normalTranslate_one (P : Subrepresentation (ρ.comp N.subtype)) :
    normalTranslate ρ N 1 P = P := by
  apply Subrepresentation.toSubmodule_injective
  change P.toSubmodule.map (ρ 1) = P.toSubmodule
  rw [map_one]
  exact Submodule.map_id _

private theorem normalTranslate_mul (g h : G) (P : Subrepresentation (ρ.comp N.subtype)) :
    normalTranslate ρ N g (normalTranslate ρ N h P) = normalTranslate ρ N (g * h) P := by
  apply Subrepresentation.toSubmodule_injective
  change (P.toSubmodule.map (ρ h)).map (ρ g) = P.toSubmodule.map (ρ (g * h))
  rw [← Submodule.map_comp, map_mul]
  rfl

private theorem normalTranslate_mono (g : G) : Monotone (normalTranslate ρ N g) :=
  fun _ _ h ↦ Submodule.map_mono h

-- Translating back by `g⁻¹` is the inverse on the whole subrepresentation lattice.
private def normalTranslateOrderIso (g : G) :
    Subrepresentation (ρ.comp N.subtype) ≃o Subrepresentation (ρ.comp N.subtype) where
  toFun := normalTranslate ρ N g
  invFun := normalTranslate ρ N g⁻¹
  left_inv P := by rw [normalTranslate_mul, inv_mul_cancel, normalTranslate_one]
  right_inv P := by rw [normalTranslate_mul, mul_inv_cancel, normalTranslate_one]
  map_rel_iff' := by
    intro P Q
    change normalTranslate ρ N g P ≤ normalTranslate ρ N g Q ↔ P ≤ Q
    refine ⟨fun h ↦ ?_, fun h ↦ normalTranslate_mono ρ N g h⟩
    simpa only [normalTranslate_mul, inv_mul_cancel, normalTranslate_one] using
      normalTranslate_mono ρ N g⁻¹ h

/-- **Clifford's theorem on semisimplicity of restriction.** Let $k$ be any field, $G$ a
finite group, and $N$ a normal subgroup of $G$. If the left $k[G]$-module $U$ of a
representation of $G$ over $k$ is simple, its restriction to $k[N]$ is semisimple, equivalently
an internal direct sum of simple $k[N]$-submodules. No characteristic condition on $k$ is needed.

Source: [P. Webb, *A Course in Finite Group Representation Theory*
(§5.3, Theorem 5.3.1 and its proof, p. 79)][webb2016course]. -/
theorem isSemisimpleModule_asModule_comp_subtype [Finite G] [IsSimpleModule k[G] ρ.asModule] :
    IsSemisimpleModule k[N] (Representation.asModule (ρ.comp N.subtype)) := by
  classical
  let σ : Representation k N V := ρ.comp N.subtype
  let : IsIrreducible ρ := (irreducible_iff_isSimpleModule_asModule ρ).mpr inferInstance
  let : Nontrivial ρ.asModule := IsSimpleModule.nontrivial k[G] ρ.asModule
  let : Nontrivial V := ρ.asModuleEquiv.injective.nontrivial
  let : Nontrivial σ.asModule := σ.asModuleEquiv.symm.injective.nontrivial
  let : FiniteDimensional k V := Module.Finite.equiv ρ.asModuleEquiv
  let : IsArtinian k[N] σ.asModule := isArtinian_of_tower k inferInstance
  obtain ⟨S, hS⟩ := IsAtomic.exists_atom (Submodule k[N] σ.asModule)
  let P : Subrepresentation σ := Subrepresentation.ofSubmodule' S
  have hP : IsAtom P :=
    (Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)).isAtom_iff P |>.mp hS
  let T (g : G) := normalTranslate ρ N g P
  let Q : Subrepresentation ρ := {
    toSubmodule := ⨆ g : G, (T g).toSubmodule
    apply_mem_toSubmodule a x hx := by
      have hm : (⨆ g : G, (T g).toSubmodule).map (ρ a) ≤ ⨆ g : G, (T g).toSubmodule := by
        rw [Submodule.map_iSup]
        apply iSup_le
        intro g
        change (normalTranslate ρ N a (normalTranslate ρ N g P)).toSubmodule ≤ _
        rw [normalTranslate_mul]
        exact le_iSup (fun g ↦ (T g).toSubmodule) (a * g)
      exact hm (Submodule.mem_map_of_mem hx) }
  have hQ : Q ≠ ⊥ := by
    intro h
    apply hP.ne_bot
    apply bot_unique
    have hp : (T 1).toSubmodule ≤ Q.toSubmodule := le_iSup (fun g ↦ (T g).toSubmodule) 1
    rw [show T 1 = P from normalTranslate_one ρ N P, h] at hp
    change P.toSubmodule ≤ (⊥ : Submodule k V) at hp ⊢
    exact hp
  have hQt : Q = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top Q).resolve_left hQ
  have hall : (⨆ g : G, (T g).asSubmodule) = (⊤ : Submodule k[N] σ.asModule) := by
    apply Submodule.restrictScalars_injective k k[N] σ.asModule
    rw [Submodule.restrictScalars_iSup]
    exact congrArg Subrepresentation.toSubmodule hQt
  apply sSup_simples_eq_top_iff_isSemisimpleModule.mp
  apply top_unique
  calc
    (⊤ : Submodule k[N] σ.asModule) = ⨆ g : G, (T g).asSubmodule := hall.symm
    _ ≤ sSup {S : Submodule k[N] σ.asModule | IsSimpleModule k[N] S} := by
      refine iSup_le fun g ↦ le_sSup ?_
      exact isSimpleModule_iff_isAtom.mpr
        ((Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)).isAtom_iff (T g) |>.mpr
          ((normalTranslateOrderIso ρ N g).isAtom_iff P |>.mpr hP))

end Representation
