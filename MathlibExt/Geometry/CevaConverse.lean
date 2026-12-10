/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic
import MathlibExt.Geometry.Affine.CevaConverse

/-!
# Converse of Ceva's theorem

In a real affine space, opposite side points different from the second endpoint, with signed
ratios whose product is one, also differ from the first endpoint. The existing affine converse
then gives concurrency or pairwise parallelism of the three cevians.

* Roger A. Johnson, *Modern Geometry: An Elementary Treatise on the Geometry of the Triangle
  and the Circle*, Houghton Mifflin, Boston, 1929, §§214–215, pp. 145–146,
  <https://archive.org/details/bwb_P9-AFM-481>.
* Kiran S. Kedlaya, *Geometry Unbound*, version of 17 January 2006,
  Theorem 5.1.1, p. 41, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>.
-/

@[expose] public section

set_option autoImplicit false

open scoped Affine BigOperators

namespace Affine.Triangle

/-- **Converse of Ceva's theorem with signed ratios.** In a real affine space, let `t` be a
triangle and let `d i` lie on the opposite side line, different from `t.points (i + 2)`.
The signed ratio `ρ i` is defined by
`d i -ᵥ t.points (i + 1) = ρ i • (t.points (i + 2) -ᵥ d i)`. If the three ratios multiply to one,
each `d i` also differs from `t.points (i + 1)`, and the cevians are concurrent or pairwise
parallel.
This includes the real affine plane and requires no Euclidean structure.

Sources: Roger A. Johnson, *Modern Geometry* (1929), §§214–215, pp. 145–146,
<https://archive.org/details/bwb_P9-AFM-481>; Kiran S. Kedlaya, *Geometry Unbound*,
version of 17 January 2006, Theorem 5.1.1, p. 41,
<https://kskedlaya.org/geometryunbound/gu-060118.pdf>. -/
public theorem ceva_converse_of_real_signed_ratios
    {V P : Type*} [AddCommGroup V] [Module ℝ V] [AffineSpace V P]
    (t : Affine.Triangle ℝ P) (d : Fin 3 → P) (ρ : Fin 3 → ℝ)
    (hd : ∀ i, d i ∈ line[ℝ, t.points (i + 1), t.points (i + 2)])
    (hne : ∀ i, d i ≠ t.points (i + 2))
    (hρ : ∀ i, d i -ᵥ t.points (i + 1) = ρ i • (t.points (i + 2) -ᵥ d i))
    (hprod : ∏ i, ρ i = 1) :
    (∀ i, d i ≠ t.points (i + 1)) ∧
      ((∃ q : P, ∀ i, q ∈ line[ℝ, t.points i, d i]) ∨
        Pairwise (fun i j =>
          (line[ℝ, t.points i, d i]).Parallel (line[ℝ, t.points j, d j])))
    := by
  refine ⟨?_, ceva_converse_of_signed_ratios t d ρ hd hne hρ hprod⟩
  have hprod_ne : (∏ i, ρ i) ≠ 0 := by
    rw [hprod]
    exact one_ne_zero
  intro i hi
  have hρne : ρ i ≠ 0 :=
    (Finset.prod_ne_zero_iff.mp hprod_ne) i (Finset.mem_univ i)
  have hv : t.points (i + 2) -ᵥ d i ≠ (0 : V) := vsub_ne_zero.mpr (hne i).symm
  have hz : ρ i • (t.points (i + 2) -ᵥ d i) = 0 := by
    simpa only [hi, vsub_self] using (hρ i).symm
  exact hv ((smul_eq_zero.mp hz).resolve_left hρne)

end Affine.Triangle
