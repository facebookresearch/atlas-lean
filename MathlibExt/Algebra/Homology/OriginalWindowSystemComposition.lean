/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.OriginalWindowSystemCycleNaturality

/-!
# Composable actual window-system morphisms and zero detection

Composition retains the supplied original total and finite-window cochain maps.
The original projection squares and bonding squares are proved by associativity.
A componentwise injective original total map reflects joint zero detection when
the target windows detect zero. This is a term-coordinate condition; no homology
or cycle-lifting conclusion is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace HomologicalComplex

universe uR u

variable {R : Type uR} [Ring R]
    {T T' T'' : CochainComplex (ModuleCat.{u} R) ℤ}
    {W W' W'' : ℕ → CochainComplex (ModuleCat.{u} R) ℤ}
    (q : ∀ r, T ⟶ W r) (q' : ∀ r, T' ⟶ W' r) (q'' : ∀ r, T'' ⟶ W'' r)
    (bond : ∀ r, W (r + 1) ⟶ W r) (bond' : ∀ r, W' (r + 1) ⟶ W' r)
    (bond'' : ∀ r, W'' (r + 1) ⟶ W'' r)

/-- **Identity morphism of the actual original window system.**

The total and all window maps are identities; both original squares commute.

Source: derived here.
-/
def OriginalWindowSystemHom.identity : OriginalWindowSystemHom q q bond bond where
  total := 𝟙 T
  window _ := 𝟙 _
  projection_comm _ := by simp only [Category.comp_id, Category.id_comp]
  bond_comm _ := by simp only [Category.comp_id, Category.id_comp]

/-- **Composition of actual original window-system morphisms.**

For systems \(A\xrightarrow fB\xrightarrow gC\), compose the actual total
and window cochain maps in diagram order \(f\,;\,g\).

Source: derived here.
-/
def OriginalWindowSystemHom.comp
    (f : OriginalWindowSystemHom q q' bond bond')
    (g : OriginalWindowSystemHom q' q'' bond' bond'') :
    OriginalWindowSystemHom q q'' bond bond'' where
  total := f.total ≫ g.total
  window r := f.window r ≫ g.window r
  projection_comm r := by
    rw [← Category.assoc, f.projection_comm, Category.assoc,
      g.projection_comm, ← Category.assoc]
  bond_comm r := by
    rw [← Category.assoc, f.bond_comm, Category.assoc,
      g.bond_comm, ← Category.assoc]

/-- **Original term zero detection.**

The actual window projections \(q_r^n\) jointly detect zero on \(T^n\).

Source: derived here.
-/
def OriginalWindowTermZeroDetection (n : ℤ) : Prop :=
  ∀ z : T.X n, (∀ r, (q r).f n z = 0) → z = 0

/-- **Original injective system maps reflect target zero detection.**

If the actual component \(f^n:T^n\to T'^n\) is injective and target
window projections detect zero, then the original source projections do too.

Source: derived here.
-/
theorem OriginalWindowSystemHom.reflects_term_zeroDetection
    (f : OriginalWindowSystemHom q q' bond bond') (n : ℤ)
    (hinjective : Function.Injective (f.total.f n).hom)
    (hdetect : OriginalWindowTermZeroDetection q' n) :
    OriginalWindowTermZeroDetection q n := by
  intro z hz
  apply hinjective
  have hf : f.total.f n z = 0 := by
    apply hdetect
    intro r
    have h := congrArg (fun a : T ⟶ W' r => a.f n z) (f.projection_comm r)
    change (f.window r).f n ((q r).f n z) = (q' r).f n (f.total.f n z) at h
    rw [hz r, map_zero] at h
    exact h.symm
  simpa only [map_zero] using hf

/-- **Original total cycle lift under a composite system map.**

An original cycle lift maps through the two supplied system maps to the actual
composite target family, retaining every finite-window cycle coordinate.

Source: derived here.
-/
theorem OriginalWindowSystemHom.comp_maps_cycle_lift
    (f : OriginalWindowSystemHom q q' bond bond')
    (g : OriginalWindowSystemHom q' q'' bond' bond'') (n : ℤ)
    (z : originalModuleCycles T n) (w : ∀ r, originalModuleCycles (W r) n)
    (hz : ∀ r, originalWindowCycleCut q n r z = w r) :
    ∀ r, originalWindowCycleCut q'' n r
      (originalModuleCycleMap n (f.total ≫ g.total) z) =
        originalModuleCycleMap n (f.window r ≫ g.window r) (w r) :=
  originalWindowSystemHom_maps_cycle_lift q q'' bond bond'' n
    (OriginalWindowSystemHom.comp q q' q'' bond bond' bond'' f g) z w hz

end HomologicalComplex
