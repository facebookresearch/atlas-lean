/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicGeometry.EllipticCurve.KummerSequence

/-!
# The Kummer sequence of an elliptic curve as a short exact sequence of discrete modules

The terms and maps of the Kummer sequence, and consequences of `TopRep.ContShortExact`: the
inclusion of the torsion is a topological embedding, and multiplication by a nonzero `m` has a
continuous section, over any algebraically closed integral extension and over the algebraic
closure.
-/

open CategoryTheory Topology
open scoped WeierstrassCurve.Affine

universe u

namespace MathlibExtTest.KummerSequence

section Galois

variable {K : Type u} [Field K] (W' : WeierstrassCurve.Affine K) (L : Type u) [Field L]
  [Algebra K L] [DecidableEq L]

example (m : ℕ) : (W'.kummerShortComplex L m).X₁ = W'.torsionTopRep L m := rfl

example (m : ℕ) : (W'.kummerShortComplex L m).X₂ = W'.pointsTopRep L := rfl

example (m : ℕ) (P : (W'⁄L).Point) : (W'.kummerShortComplex L m).g.hom P = (m : ℤ) • P := rfl

example (m : ℕ) (P : Submodule.torsionBy ℤ (W'⁄L).Point m) :
    (W'.kummerShortComplex L m).f.hom P = (P : (W'⁄L).Point) := rfl

variable [IsAlgClosed L] [Algebra.IsIntegral K L] [W'.IsElliptic]

example {m : ℕ} (hm : m ≠ 0) : IsEmbedding (W'.kummerShortComplex L m).f :=
  (W'.kummerShortComplex_contShortExact L hm).isEmbedding_f

example {m : ℕ} (hm : m ≠ 0) :
    ∃ s : C((W'.kummerShortComplex L m).X₃, (W'.kummerShortComplex L m).X₂),
      ∀ z, (W'.kummerShortComplex L m).g (s z) = z :=
  (W'.kummerShortComplex_contShortExact L hm).exists_section

example : TopRep.ContShortExact (W'.kummerShortComplex L 2) :=
  W'.kummerShortComplex_contShortExact L two_ne_zero

end Galois

section Absolute

variable {K : Type u} [Field K] (W : WeierstrassCurve K) [DecidableEq (AlgebraicClosure K)]

example (m : ℕ) : (W.kummerShortComplex m).X₂ = W.galoisPoints := rfl

example (m : ℕ) : (W.kummerShortComplex m).X₁ = W.galoisTorsion m := rfl

example [W.IsElliptic] {m : ℕ} (hm : m ≠ 0) :
    Continuous fun p : Field.absoluteGaloisGroup K × (W.kummerShortComplex m).X₂ ↦
      (W.kummerShortComplex m).X₂.ρ p.1 p.2 :=
  (W.kummer_contShortExact hm).continuous_smul

end Absolute

end MathlibExtTest.KummerSequence
