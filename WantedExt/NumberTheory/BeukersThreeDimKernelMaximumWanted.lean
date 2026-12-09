/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Order.Filter.Extr
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Topology.Basic

@[expose] public section

namespace MetaMathlibExt

/-! # Maximum of the three-dimensional Beukers kernel
-/

noncomputable def beukersKernel3 (x y z : ℝ) : ℝ :=
  if 0 < 1 - (1 - x * y) * z then
    x * (1 - x) * y * (1 - y) * z * (1 - z) / (1 - (1 - x * y) * z)
  else 0

/--
**Maximum of the three-dimensional Beukers kernel.** The function
$f_3(x, y, z) = \frac{x(1-x)y(1-y)z(1-z)}{1 - (1-xy)z}$, defined where
$1 - (1-xy)z > 0$ on $[0,1]^3$ and extended continuously by $0$ on the boundary
locus $\{z = 1,\ xy = 0\}$, attains its global maximum on $[0,1]^3$ uniquely at
$(x, y, z) = (\sqrt{2}-1,\ \sqrt{2}-1,\ 1/\sqrt{2})$, with value
$\max_{(x,y,z) \in [0,1]^3} f_3(x, y, z) = (\sqrt{2}-1)^4 = 17 - 12\sqrt{2}$.

Source: F. Beukers, *A note on the irrationality of $\zeta(2)$ and $\zeta(3)$*,
*Bulletin of the London Mathematical Society* 11 (1979), no. 3, pp. 268–272,
pp. 271–272, https://doi.org/10.1112/blms/11.3.268
-/
public theorem_wanted beukersKernel3_maximum :
    ContinuousOn (fun q : ℝ × ℝ × ℝ => beukersKernel3 q.1 q.2.1 q.2.2)
      (Set.Icc ((0, 0, 0) : ℝ × ℝ × ℝ) ((1, 1, 1) : ℝ × ℝ × ℝ)) ∧
    (Real.sqrt 2 - 1, Real.sqrt 2 - 1, 1 / Real.sqrt 2) ∈
      Set.Icc ((0, 0, 0) : ℝ × ℝ × ℝ) ((1, 1, 1) : ℝ × ℝ × ℝ) ∧
    IsMaxOn (fun q : ℝ × ℝ × ℝ => beukersKernel3 q.1 q.2.1 q.2.2)
      (Set.Icc ((0, 0, 0) : ℝ × ℝ × ℝ) ((1, 1, 1) : ℝ × ℝ × ℝ))
      (Real.sqrt 2 - 1, Real.sqrt 2 - 1, 1 / Real.sqrt 2) ∧
    (∀ q ∈ Set.Icc ((0, 0, 0) : ℝ × ℝ × ℝ) ((1, 1, 1) : ℝ × ℝ × ℝ),
      beukersKernel3 q.1 q.2.1 q.2.2 =
        beukersKernel3 (Real.sqrt 2 - 1) (Real.sqrt 2 - 1) (1 / Real.sqrt 2) →
      q = (Real.sqrt 2 - 1, Real.sqrt 2 - 1, 1 / Real.sqrt 2)) ∧
    beukersKernel3 (Real.sqrt 2 - 1) (Real.sqrt 2 - 1) (1 / Real.sqrt 2) =
      (Real.sqrt 2 - 1) ^ 4 ∧
    (Real.sqrt 2 - 1) ^ 4 = 17 - 12 * Real.sqrt 2

end MetaMathlibExt
