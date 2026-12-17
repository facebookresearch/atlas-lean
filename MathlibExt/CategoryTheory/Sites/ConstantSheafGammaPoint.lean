/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.EpiMono
public import Mathlib.CategoryTheory.Adjunction.FullyFaithful

/-!
# A point detects the original constant-sheaf global-sections unit

A point of a site gives a native skyscraper sheaf. At a terminal object,
transpose the diagonal into that skyscraper using the original constant
sheaf adjunction. Projection at the unique terminal fiber gives a
retraction of the original constant-sheaf/global-sections unit.

Only products indexed in the point universe and native weak sheafification
are required of the coefficient category. No faithfulness or nonzero-unit
hypothesis is used, and no alternative constant-sheaf functor is defined.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uC vC w uA vA

namespace CategoryTheory.GrothendieckTopology.Point

variable {C : Type uC} [Category.{vC} C] [LocallySmall.{w} C] [HasTerminal C]
variable (J : GrothendieckTopology C) (A : Type uA) [Category.{vA} A]
variable [HasWeakSheafify J A] [HasProducts.{w} A]

/-- A native point supplies a retraction of the original constant-sheaf
global-sections unit on every coefficient object. -/
theorem constantSheafGammaUnit_has_retraction (Φ : Point.{w} J) (M : A) :
    ∃ (r : (Sheaf.Γ J A).obj ((constantSheaf J A).obj M) ⟶ M),
      (constantSheafΓAdj J A).unit.app M ≫ r = 𝟙 M := by
  let T := ⊤_ C
  let hT : IsTerminal T := terminalIsTerminal
  letI : Unique (Φ.fiber.obj T) := Φ.uniqueFiberObj T hT
  let x : Φ.fiber.obj T := default
  let K := Φ.skyscraperSheaf M
  let d : M ⟶ ((sheafSections J A).obj (op T)).obj K :=
    Pi.lift (fun (_ : Φ.fiber.obj T) => 𝟙 M)
  let adj := constantSheafAdj J A hT
  let a : (constantSheaf J A).obj M ⟶ K := (adj.homEquiv M K).symm d
  let e := Sheaf.ΓNatIsoSheafSections J A hT
  let p : ((sheafSections J A).obj (op T)).obj K ⟶ M :=
    Pi.π (fun (_ : Φ.fiber.obj T) => M) x
  let r := e.hom.app ((constantSheaf J A).obj M) ≫
    ((sheafSections J A).obj (op T)).map a ≫ p
  have hu : (constantSheafΓAdj J A).unit.app M ≫
      e.hom.app ((constantSheaf J A).obj M) = adj.unit.app M :=
    (constantSheafΓAdj J A).unit_rightAdjointUniq_hom_app adj M
  have ha : adj.unit.app M ≫ ((sheafSections J A).obj (op T)).map a = d :=
    (adj.homEquiv M K).apply_symm_apply d
  have hp : d ≫ p = 𝟙 M :=
    Pi.lift_comp_π (fun (_ : Φ.fiber.obj T) => 𝟙 M) x
  refine ⟨r, ?_⟩
  dsimp only [r]
  rw [reassoc_of% hu, reassoc_of% ha]
  exact hp

/-- Let $\Phi$ be a point of a locally small site $(C,J)$ with a terminal object, and let
$A$ admit weak sheafification and products indexed in the point universe. For every $M\in A$,
the original constant-sheaf/global-sections unit $M\to\Gamma(\Delta M)$ is split monic. -/
theorem constantSheafGammaUnit_isSplitMono (Φ : Point.{w} J) (M : A) :
    IsSplitMono ((constantSheafΓAdj J A).unit.app M) := by
  obtain ⟨r, hr⟩ := constantSheafGammaUnit_has_retraction J A Φ M
  exact IsSplitMono.mk' { retraction := r, id := hr }

/-- Let $\Phi$ be a point of a locally small site $(C,J)$ with a terminal object, and let
$A$ admit weak sheafification and products indexed in the point universe. Each original unit
component $M\to\Gamma(\Delta M)$, for $M\in A$, is a monomorphism. -/
theorem constantSheafGammaUnit_mono (Φ : Point.{w} J) (M : A) :
    Mono ((constantSheafΓAdj J A).unit.app M) := by
  letI : IsSplitMono ((constantSheafΓAdj J A).unit.app M) :=
    constantSheafGammaUnit_isSplitMono J A Φ M
  infer_instance

/-- Let $(C,J)$ be a locally small site with a terminal object and a point $\Phi$, and let
$A$ admit weak sheafification and products indexed in the point universe. The original
constant-sheaf functor $\Delta:A\to\operatorname{Sheaf}(J,A)$ is faithful on coefficient maps. -/
theorem constantSheaf_faithful_of_point (Φ : Point.{w} J) : (constantSheaf J A).Faithful := by
  letI : ∀ M : A, Mono ((constantSheafΓAdj J A).unit.app M) :=
    fun M => constantSheafGammaUnit_mono J A Φ M
  exact (constantSheafΓAdj J A).faithful_L_of_mono_unit_app

end CategoryTheory.GrothendieckTopology.Point
