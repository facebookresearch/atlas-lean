/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Actual boundary witnesses for graded Hom-complex products

The native differential has a sign in the left-factor boundary term.
The witnesses below retain this sign and the original cochain degrees.
They prove that a product with a boundary is a boundary on either side.

For actual homotopies, the original degree minus one cochain gives a concrete
witness for precomposition or postcomposition of any cocycle. These are
calculations of actual representatives before the native quotient is formed.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.HomComplex

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M : CochainComplex C ℤ}

private theorem sign_mul_sign (n : ℤ) : n.negOnePow * n.negOnePow = 1 := by
  rw [← Int.negOnePow_add, ← two_mul, Int.negOnePow_two_mul]

/-- **The actual witness for a left boundary product retains the native sign.**

**Hypotheses.** Let `C` be preadditive with independent worlds, let `w`
be a degree `p` cochain from `K` to `L`, and let `z` be a degree `m`
cocycle from `L` to `M`. The witness is `m.negOnePow • (w.comp z)`
in degree `p+m`. Its sign is the native unit in the left differential term.

Source: derived here. -/
def leftBoundaryProductWitness {p m : ℤ} (w : Cochain K L p) (z : Cocycle L M m) :
    Cochain K M (p + m) := m.negOnePow • w.comp (z : Cochain L M m) rfl

/-- **The signed actual witness has the original left-boundary product as differential.**

**Hypotheses.** In a preadditive category take `w : Cochain K L p`,
`z : Cocycle L M m`, and integer equations `p+1=n`, `n+m=t`.
The witness of degree `p+m` has differential
`(δ p n w).comp z` in degree `t`, using the original degree equation.
The native sign cancels because its actual unit square is one.

Source: derived here. -/
theorem δ_leftBoundaryProductWitness {p n m t : ℤ}
    (w : Cochain K L p) (z : Cocycle L M m) (hp : p + 1 = n) (hnt : n + m = t) :
    δ (p + m) t (leftBoundaryProductWitness w z) =
      (δ p n w).comp (z : Cochain L M m) hnt := by
  have hpt : (p + m) + 1 = t := by rw [add_right_comm, hp, hnt]
  dsimp [leftBoundaryProductWitness]
  rw [δ_units_smul, δ_comp w (z : Cochain L M m) rfl n (m + 1) t hpt hp rfl]
  simp only [Cocycle.δ_eq_zero, Cochain.comp_zero, zero_add]
  rw [smul_smul, sign_mul_sign, one_smul]

/-- **An actual left boundary remains a boundary after the original graded product.**

**Hypotheses.** In a preadditive category take cocycles `z : K → L`
and `w : L → M` of degrees `n,m`, with `n+m=t`. If `z` is a native
coboundary, their actual native product is a native coboundary.
Its witness is constructed from the original witness of `z` and `w`.

Source: derived here. -/
theorem cocycle_comp_mem_coboundaries_left {n m t : ℤ}
    (z : Cocycle K L n) (w : Cocycle L M m) (hnt : n + m = t)
    (hz : z ∈ coboundaries K L n) : z.comp w hnt ∈ coboundaries K M t := by
  obtain ⟨p, hp, a, ha⟩ := hz
  have hpt : (p + m) + 1 = t := by rw [add_right_comm, hp, hnt]
  apply (mem_coboundaries_iff (z.comp w hnt) (p + m) hpt).mpr
  refine ⟨leftBoundaryProductWitness a w, ?_⟩
  rw [δ_leftBoundaryProductWitness a w hp hnt, ha]
  rfl

/-- **The actual witness for a right boundary product has the native composite degree.**

**Hypotheses.** Let `C` be preadditive with independent worlds, let `z`
be a degree `n` cocycle from `K` to `L`, and let `w` be a degree `p`
cochain from `L` to `M`. The actual witness is `z.comp w` in degree `n+p`.
The right differential term has coefficient one in the native formula.

Source: derived here. -/
def rightBoundaryProductWitness {n p : ℤ} (z : Cocycle K L n) (w : Cochain L M p) :
    Cochain K M (n + p) := (z : Cochain K L n).comp w rfl

/-- **The right actual witness has the original right-boundary product as differential.**

**Hypotheses.** In a preadditive category take `z : Cocycle K L n`,
`w : Cochain L M p` and integer equations `p+1=m`, `n+m=t`.
The witness of degree `n+p` has differential `z.comp (δ p m w)`
in degree `t`, with the original degree equation and coefficient one.

Source: derived here. -/
theorem δ_rightBoundaryProductWitness {n p m t : ℤ}
    (z : Cocycle K L n) (w : Cochain L M p) (hp : p + 1 = m) (hnt : n + m = t) :
    δ (n + p) t (rightBoundaryProductWitness z w) =
      (z : Cochain K L n).comp (δ p m w) hnt := by
  have hpt : (n + p) + 1 = t := by rw [add_assoc, hp, hnt]
  dsimp [rightBoundaryProductWitness]
  rw [δ_comp (z : Cochain K L n) w rfl (n + 1) m t hpt rfl hp]
  simp only [Cocycle.δ_eq_zero, Cochain.zero_comp, smul_zero, add_zero]

/-- **An actual right boundary remains a boundary after the original graded product.**

**Hypotheses.** In a preadditive category take composable cocycles `z,w`
of degrees `n,m`, with `n+m=t`. If `w` is a native coboundary,
their actual native product is a native coboundary. Its witness uses the
original witness of `w` and the actual cocycle `z`.

Source: derived here. -/
theorem cocycle_comp_mem_coboundaries_right {n m t : ℤ}
    (z : Cocycle K L n) (w : Cocycle L M m) (hnt : n + m = t)
    (hw : w ∈ coboundaries L M m) : z.comp w hnt ∈ coboundaries K M t := by
  obtain ⟨p, hp, b, hb⟩ := hw
  have hpt : (n + p) + 1 = t := by rw [add_assoc, hp, hnt]
  apply (mem_coboundaries_iff (z.comp w hnt) (n + p) hpt).mpr
  refine ⟨rightBoundaryProductWitness z b, ?_⟩
  rw [δ_rightBoundaryProductWitness z b hp hnt, hb]
  rfl

/-- **The precomposition homotopy witness retains its actual degree minus one cochain.**

**Hypotheses.** Let `C` be preadditive, let `f,g : K ⟶ L` be actual
cochain maps, supply `h : Homotopy f g`, and take a degree `n` cocycle
`z : L → M`. The witness is the actual native left-boundary-product witness
of `Cochain.ofHomotopy h` and `z`, in degree `-1+n`.

Source: derived here. -/
def precompHomotopyWitness {f g : K ⟶ L} (h : Homotopy f g) {n : ℤ}
    (z : Cocycle L M n) : Cochain K M ((-1 : ℤ) + n) :=
  leftBoundaryProductWitness (Cochain.ofHomotopy h) z

/-- **The actual signed homotopy witness gives the difference of precomposed cocycles.**

**Hypotheses.** In a preadditive category take actual cochain maps `f,g`,
an actual homotopy `h : Homotopy f g` and a degree `n` cocycle `z : L → M`.
The original signed witness has differential `z.precomp f - z.precomp g`
in degree `n`. This is a calculation before passing to cohomology.

Source: derived here. -/
theorem δ_precompHomotopyWitness {f g : K ⟶ L} (h : Homotopy f g) {n : ℤ}
    (z : Cocycle L M n) :
    δ ((-1 : ℤ) + n) n (precompHomotopyWitness h z) =
      (z.precomp f - z.precomp g : Cocycle K M n) := by
  dsimp [precompHomotopyWitness]
  rw [δ_leftBoundaryProductWitness (Cochain.ofHomotopy h) z (by decide) (zero_add n),
    δ_ofHomotopy, Cochain.sub_comp]
  rfl

/-- **Actual homotopic precomposition maps give the same class of any cocycle.**

**Hypotheses.** In a preadditive category take `f,g : K ⟶ L`, an actual
homotopy between them, and any degree `n` cocycle `z : L → M`.
The actual precomposed cocycles represent the same native class.
The original signed degree minus one homotopy witness proves the quotient relation.

Source: derived here. -/
theorem mk_precomp_eq_of_homotopy {f g : K ⟶ L} (h : Homotopy f g) {n : ℤ}
    (z : Cocycle L M n) :
    CohomologyClass.mk (z.precomp f) = CohomologyClass.mk (z.precomp g) := by
  apply (CohomologyClass.mk_eq_mk_iff _ _).mpr
  have hn : ((-1 : ℤ) + n) + 1 = n := by rw [add_right_comm]; simp
  exact (mem_coboundaries_iff (z.precomp f - z.precomp g) ((-1 : ℤ) + n) hn).mpr
    ⟨precompHomotopyWitness h z, δ_precompHomotopyWitness h z⟩

/-- **The postcomposition homotopy witness retains the original unscaled composite.**

**Hypotheses.** Let `C` be preadditive, let `f,g : L ⟶ M` be actual
cochain maps, supply `h : Homotopy f g`, and take a degree `n` cocycle
`z : K → L`. The witness is the native right-boundary product of `z`
and `Cochain.ofHomotopy h`, in degree `n-1` written as `n+(-1)`.

Source: derived here. -/
def postcompHomotopyWitness {f g : L ⟶ M} (h : Homotopy f g) {n : ℤ}
    (z : Cocycle K L n) : Cochain K M (n + (-1 : ℤ)) :=
  rightBoundaryProductWitness z (Cochain.ofHomotopy h)

/-- **The actual postcomposition witness gives the difference of postcomposed cocycles.**

**Hypotheses.** In a preadditive category take actual cochain maps `f,g`,
an actual homotopy between them and a degree `n` cocycle `z : K → L`.
The original unscaled witness has differential `z.postcomp f - z.postcomp g`
in degree `n`, retaining the native right differential coefficient.

Source: derived here. -/
theorem δ_postcompHomotopyWitness {f g : L ⟶ M} (h : Homotopy f g) {n : ℤ}
    (z : Cocycle K L n) :
    δ (n + (-1 : ℤ)) n (postcompHomotopyWitness h z) =
      (z.postcomp f - z.postcomp g : Cocycle K M n) := by
  dsimp [postcompHomotopyWitness]
  rw [δ_rightBoundaryProductWitness z (Cochain.ofHomotopy h) (by decide) (add_zero n),
    δ_ofHomotopy, Cochain.comp_sub]
  rfl

/-- **Actual homotopic postcomposition maps give the same class of any cocycle.**

**Hypotheses.** In a preadditive category take `f,g : L ⟶ M`, an actual
homotopy between them, and a degree `n` cocycle `z : K → L`.
The actual postcomposed cocycles represent the same native cohomology class,
using the original lower-degree unscaled homotopy witness.

Source: derived here. -/
theorem mk_postcomp_eq_of_homotopy {f g : L ⟶ M} (h : Homotopy f g) {n : ℤ}
    (z : Cocycle K L n) :
    CohomologyClass.mk (z.postcomp f) = CohomologyClass.mk (z.postcomp g) := by
  apply (CohomologyClass.mk_eq_mk_iff _ _).mpr
  have hn : (n + (-1 : ℤ)) + 1 = n := by rw [add_assoc]; simp
  exact (mem_coboundaries_iff (z.postcomp f - z.postcomp g) (n + (-1 : ℤ)) hn).mpr
    ⟨postcompHomotopyWitness h z, δ_postcompHomotopyWitness h z⟩

end CochainComplex.HomComplex
