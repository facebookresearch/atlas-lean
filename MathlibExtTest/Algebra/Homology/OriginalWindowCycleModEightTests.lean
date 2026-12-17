/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CoefficientOriginalWindowCycleNaturality
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic

/-!
# Actual identity-window cycles and nonidentity scalar-three coefficients

The original complex is the single module ZMod eight. Each supplied window is
that same original complex, with identity cuts and identity bonds. An actual
scalar-three coefficient transformation gives a nonzero nonidentity system map.
Its original cycle map retains the scalar coefficient at degree zero. Zero
detection is supplied by the actual depth-zero identity cut, not by an expected
cycle-lifting or infinity-comparison result.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory HomologicalComplex

namespace CochainComplex.OriginalWindowCycleModEight

/-- **Original integer-module category.**

Use \(C=\mathrm{Mod}_{\mathbb Z}\) in universe zero.

Source: derived here.
-/
abbrev C := ModuleCat.{0} ℤ

/-- **Original nonzero coefficient module.**

Use \(M=\mathbb Z/8\mathbb Z\) with its native integer-module action.

Source: derived here.
-/
abbrev M : C := ModuleCat.of ℤ (ZMod 8)

/-- **Original single coefficient complex.**

The actual cochain complex is \(T=M[0]\) in integer degrees.

Source: derived here.
-/
def T : CochainComplex C ℤ := (CochainComplex.singleFunctor C (0 : ℤ)).obj M

/-- **Original constant window family.**

Every actual finite-window complex is \(W_r=T\).

Source: derived here.
-/
def W (_ : ℕ) : CochainComplex C ℤ := T

/-- **Actual original total-to-window cuts.**

Each original cut \(q_r:T\to W_r\) is the identity.

Source: derived here.
-/
def q (r : ℕ) : T ⟶ W r := 𝟙 T

/-- **Actual original window bonds.**

Each original bond \(b_r:W_{r+1}\to W_r\) is the identity.

Source: derived here.
-/
def bond (r : ℕ) : W (r + 1) ⟶ W r := 𝟙 T

/-- **Actual scalar-three coefficient transformation.**

Use \(η_N=3\,1_N\) for every original integer module \(N\).

Source: derived here.
-/
def scalarThree : 𝟭 C ⟶ 𝟭 C where
  app N := ModuleCat.ofHom (3 • LinearMap.id : N →ₗ[ℤ] N)
  naturality f := by
    apply ModuleCat.hom_ext
    ext x
    change (3 : ℤ) • f.hom x = f.hom ((3 : ℤ) • x)
    exact (f.hom.map_smul _ _).symm

/-- **Actual coefficient system morphism.**

The scalar-three natural transformation gives the original total and window
maps between the native identity-coefficient systems.

Source: derived here.
-/
def coefficientSystemHom :=
  coefficientOriginalWindowSystemHom (𝟭 C) (𝟭 C) T W q bond scalarThree

/-- **Original depth-zero cut detects every term.**

For every integer \(n\), zero in all original identity cuts implies \(z=0\).

Source: derived here.
-/
theorem original_term_zeroDetection (n : ℤ) : OriginalWindowTermZeroDetection q n := by
  intro z hz
  exact hz 0

/-- **Original scalar-three coefficient value is nonzero.**

At the actual module \(M\), \(η_M(1)=3\neq0\).

Source: derived here.
-/
theorem scalarThree_one_ne_zero : (scalarThree.app M).hom (1 : ZMod 8) ≠ 0 := by
  change (3 : ℤ) • (1 : ZMod 8) ≠ 0
  norm_num [zsmul_eq_mul]

/-- **Original scalar-three coefficient transformation is nonidentity.**

The actual transformation \(η\neq1\), since its original value on \(1\in M\)
is three rather than one.

Source: derived here.
-/
theorem scalarThree_ne_id : scalarThree ≠ 𝟙 (𝟭 C) := by
  intro h
  have hh := congrArg (fun η : 𝟭 C ⟶ 𝟭 C => (η.app M).hom (1 : ZMod 8)) h
  change (3 : ℤ) • (1 : ZMod 8) = 1 at hh
  norm_num [zsmul_eq_mul] at hh

/-- **Actual original coefficient cycle-cut square.**

The scalar-three cycle maps commute with each actual original identity cut.

Source: derived here.
-/
theorem scalarThree_cycleCut_square (n : ℤ) (r : ℕ) :
    (originalModuleCycleMap n
      ((NatTrans.mapHomologicalComplex scalarThree (.up ℤ)).app (W r))).comp
      (originalWindowCycleCut
        (fun s => ((𝟭 C).mapHomologicalComplex (.up ℤ)).map (q s)) n r) =
    (originalWindowCycleCut
      (fun s => ((𝟭 C).mapHomologicalComplex (.up ℤ)).map (q s)) n r).comp
      (originalModuleCycleMap n
        ((NatTrans.mapHomologicalComplex scalarThree (.up ℤ)).app T)) :=
  coefficientOriginalWindowCycleCut_naturality (𝟭 C) (𝟭 C) T W q bond scalarThree n r

/-- **Actual original coefficient cycle-bond square.**

The scalar-three original cycle maps commute with every original identity bond.

Source: derived here.
-/
theorem scalarThree_cycleBond_square (n : ℤ) (r : ℕ) :
    (originalModuleCycleMap n
      ((NatTrans.mapHomologicalComplex scalarThree (.up ℤ)).app (W r))).comp
      (originalWindowCycleBondMap
        (fun s => ((𝟭 C).mapHomologicalComplex (.up ℤ)).map (bond s)) n r) =
    (originalWindowCycleBondMap
      (fun s => ((𝟭 C).mapHomologicalComplex (.up ℤ)).map (bond s)) n r).comp
      (originalModuleCycleMap n
        ((NatTrans.mapHomologicalComplex scalarThree (.up ℤ)).app (W (r + 1)))) :=
  coefficientOriginalWindowCycleBond_naturality (𝟭 C) (𝟭 C) T W q bond scalarThree n r

end CochainComplex.OriginalWindowCycleModEight
