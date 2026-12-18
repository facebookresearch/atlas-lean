/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplexRepresentativeTransport
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexCohomology

/-!
# Cocycles and actual coboundaries of comparison-map readers

The native precomposition and postcomposition of cocycles give the reader
associated with two actual cochain isomorphisms. Its underlying cochain is
the graded representative reader, with the same differential and composition.

The actual coboundary witness is transported in degree one lower. Thus both
directions preserve coboundaries, without an assumed cohomology comparison.
This supplies the representative data needed by the native quotient constructor.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.HomComplex.Cocycle

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {K L M K' L' M' K'' L'' : CochainComplex C ℤ}

/-- **The actual cocycle reader uses native precomposition and postcomposition.**

**Hypotheses.** Let `C` be preadditive with independent worlds. Let
`a : K ≅ K'`, `b : L ≅ L'` be actual cochain isomorphisms and let `z`
be a degree `n` cocycle of the native Hom complex. The result is its native
precomposition by `a.inv`, followed by postcomposition by `b.hom`.

Source: derived here. -/
def transport (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cocycle K L n) :
    Cocycle K' L' n := (z.precomp a.inv).postcomp b.hom

/-- **The cocycle reader has the original graded representative.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` cocycle `z`.
Its underlying cochain is exactly the previously defined graded reader.

Source: derived here. -/
@[simp]
theorem coe_transport (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cocycle K L n) :
    (transport a b z : Cochain K' L' n) = Cochain.transport a b (z : Cochain K L n) := rfl

/-- **The cocycle reader retains each actual component arrow.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, a degree `n` cocycle `z` and integers
`p,q` with `p+n=q`. Its component is the original component between the
inverse source comparison and the forward target comparison.

Source: derived here. -/
theorem transport_v (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cocycle K L n)
    (p q : ℤ) (hpq : p + n = q) :
    (transport a b z : Cochain K' L' n).v p q hpq =
      a.inv.f p ≫ (z : Cochain K L n).v p q hpq ≫ b.hom.f q := by
  exact Cochain.transport_v a b (z : Cochain K L n) p q hpq

/-- **The cocycle reader preserves zero.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and any integer degree `n`.
The zero cocycle is sent to the zero cocycle in that same degree.

Source: derived here. -/
@[simp]
theorem transport_zero (a : K ≅ K') (b : L ≅ L') (n : ℤ) :
    transport a b (0 : Cocycle K L n) = 0 := by
  apply Cocycle.ext
  simp

/-- **The cocycle reader preserves sums.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and degree `n` cocycles `z,w`.
The reader sends their sum to the sum of the same transported cocycles.

Source: derived here. -/
@[simp]
theorem transport_add (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z w : Cocycle K L n) :
    transport a b (z + w) = transport a b z + transport a b w := by
  apply Cocycle.ext
  simp

/-- **The cocycle reader preserves negatives.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` cocycle `z`.
The negative is transported with its original sign.

Source: derived here. -/
@[simp]
theorem transport_neg (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z : Cocycle K L n) :
    transport a b (-z) = -transport a b z := by
  apply Cocycle.ext
  simp

/-- **The cocycle reader preserves differences.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and degree `n` cocycles `z,w`.
Their difference is sent to the difference of their actual readers.

Source: derived here. -/
@[simp]
theorem transport_sub (a : K ≅ K') (b : L ≅ L') {n : ℤ} (z w : Cocycle K L n) :
    transport a b (z - w) = transport a b z - transport a b w := by
  apply Cocycle.ext
  simp

/-- **The actual cocycle reader is additive.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and an integer degree `n`.
The already defined cocycle reader is an additive map of the native groups.
Its function is unchanged; no cohomology equivalence is supplied.

Source: derived here. -/
def transportAddMonoidHom (a : K ≅ K') (b : L ≅ L') (n : ℤ) :
    Cocycle K L n →+ Cocycle K' L' n where
  toFun := transport a b
  map_zero' := transport_zero a b n
  map_add' := transport_add a b

/-- **Identity cochain comparisons retain the original cocycle.**

**Hypotheses.** Let `C` be preadditive and let `z` be a degree `n` cocycle
between arbitrary integer-indexed complexes `K,L`.
Transport through their identity isomorphisms leaves `z` unchanged.

Source: derived here. -/
@[simp]
theorem transport_refl {n : ℤ} (z : Cocycle K L n) :
    transport (Iso.refl K) (Iso.refl L) z = z := by
  apply Cocycle.ext
  simp

/-- **Reverse comparisons recover the original cocycle.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` cocycle `z`.
The two actual inverse comparisons undo the original reader.

Source: derived here. -/
@[simp]
theorem transport_symm_transport (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (z : Cocycle K L n) : transport a.symm b.symm (transport a b z) = z := by
  apply Cocycle.ext
  simp

/-- **Successive comparison paths agree on cocycles.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `a' : K' ≅ K''`, `b : L ≅ L'`, `b' : L' ≅ L''`
and a degree `n` cocycle `z`. Transport through these two paths equals
transport through the composed source and target comparison maps.

Source: derived here. -/
theorem transport_trans (a : K ≅ K') (a' : K' ≅ K'')
    (b : L ≅ L') (b' : L' ≅ L'') {n : ℤ} (z : Cocycle K L n) :
    transport a' b' (transport a b z) = transport (a ≪≫ a') (b ≪≫ b') z := by
  apply Cocycle.ext
  simp only [coe_transport]
  exact Cochain.transport_trans a a' b b' (z : Cochain K L n)

/-- **The reader preserves the actual degree-zero cocycle of a cochain map.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a cochain map `f : K ⟶ L`.
The result is the native cocycle of `a.homCongr b f`, retaining `f` itself.

Source: derived here. -/
theorem transport_ofHom (a : K ≅ K') (b : L ≅ L') (f : K ⟶ L) :
    transport a b (ofHom f) = ofHom (a.homCongr b f) := by
  apply Cocycle.ext
  change Cochain.transport a b (Cochain.ofHom f) = Cochain.ofHom (a.homCongr b f)
  exact Cochain.transport_ofHom a b f

/-- **The cocycle reader preserves graded composition.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'`, `c : M ≅ M'`, a degree `n` cocycle `z`,
a degree `m` cocycle `w` with the common middle complex `L`, and `n+m=t`.
Their original native composite is retained by the three comparison maps.

Source: derived here. -/
theorem transport_comp (a : K ≅ K') (b : L ≅ L') (c : M ≅ M')
    {n m t : ℤ} (z : Cocycle K L n) (w : Cocycle L M m) (hnm : n + m = t) :
    transport a c (z.comp w hnm) = (transport a b z).comp (transport b c w) hnm := by
  apply Cocycle.ext
  change Cochain.transport a c ((z : Cochain K L n).comp (w : Cochain L M m) hnm) =
    (Cochain.transport a b (z : Cochain K L n)).comp
      (Cochain.transport b c (w : Cochain L M m)) hnm
  exact Cochain.transport_comp a b c (z : Cochain K L n) (w : Cochain L M m) hnm

/-- **An actual coboundary witness transports in its original lower degree.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` cocycle `z` that is a native
coboundary. A witness of degree `m`, with `m+1=n`, is sent to its actual
graded reader in that same degree. Its boundary is the transported cocycle.

Source: derived here. -/
theorem transport_mem_coboundaries (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (z : Cocycle K L n) (hz : z ∈ coboundaries K L n) :
    transport a b z ∈ coboundaries K' L' n := by
  obtain ⟨m, hm, w, hw⟩ := hz
  apply (mem_coboundaries_iff (transport a b z) m hm).mpr
  refine ⟨Cochain.transport a b w, ?_⟩
  rw [Cochain.transport_δ, hw]
  rfl

/-- **Actual comparisons preserve and reflect the native coboundary condition.**

**Hypotheses.** In a preadditive category take actual cochain isomorphisms
`a : K ≅ K'`, `b : L ≅ L'` and a degree `n` cocycle `z`.
The original cocycle is a coboundary exactly when its reader is one.
Reflection uses the explicit reverse reader, with no quotient outcome premise.

Source: derived here. -/
theorem transport_mem_coboundaries_iff (a : K ≅ K') (b : L ≅ L') {n : ℤ}
    (z : Cocycle K L n) : transport a b z ∈ coboundaries K' L' n ↔
      z ∈ coboundaries K L n := by
  constructor
  · intro h
    simpa using transport_mem_coboundaries a.symm b.symm (transport a b z) h
  · exact transport_mem_coboundaries a b z

end CochainComplex.HomComplex.Cocycle
