/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.MichaelisMenten

/-! # Eadie–Hofstee form of the Michaelis–Menten rate law -/

@[expose] public section

namespace WantedExt.Biology.EadieHofsteeWanted

open Filter Topology Set
open MathlibExt.Biology.Dynamics.MichaelisMenten

/-- For positive `V` and `KM`, the Michaelis–Menten rate `v` satisfies the Eadie–Hofstee identity
`v(s) = V - KM * (v(s) / s)` for every `s > 0`. Its plot `(v(s) / s, v(s))`, for `s > 0`, is exactly
the open segment of `y = V - KM * x` with `0 < x < V / KM`. As substrate increases, the first
coordinate strictly decreases and the second strictly increases. The right-sided limit at zero is
`(V / KM, 0)`, and the limit at infinity is `(0, V)`. The supporting line has slope `-KM`, vertical
intercept `V`, and horizontal intercept `V / KM`; the intercepts are limiting endpoints excluded
from the plotted segment.

Source: J. E. Dowd and D. S. Riggs, "A comparison of estimates of Michaelis–Menten
kinetic constants from various linear transformations", Journal of Biological Chemistry
240(2) (1965), 863–869, Equation 1a,
https://www.jbc.org/article/S0021-9258(17)45254-9/pdf.
See also B. H. J. Hofstee, Science 116 (1952), 329, cited there for this plot. -/
public theorem_wanted mmRate_eadieHofstee (V KM : ℝ) (hV : 0 < V) (hK : 0 < KM) :
    (∀ s : ℝ, 0 < s → mmRate V KM s = V - KM * (mmRate V KM s / s)) ∧
      (∀ x y : ℝ,
        (∃ s : ℝ, 0 < s ∧ x = mmRate V KM s / s ∧ y = mmRate V KM s) ↔
          y = V - KM * x ∧ 0 < x ∧ x < V / KM) ∧
      StrictAntiOn (fun s : ℝ => mmRate V KM s / s) (Ioi 0) ∧
      StrictMonoOn (mmRate V KM) (Ioi 0) ∧
      Tendsto (fun s : ℝ => (mmRate V KM s / s, mmRate V KM s))
        (nhdsWithin 0 (Ioi 0)) (𝓝 (V / KM, 0)) ∧
      Tendsto (fun s : ℝ => (mmRate V KM s / s, mmRate V KM s))
        atTop (𝓝 (0, V)) ∧
      (∀ x : ℝ, HasDerivAt (fun x : ℝ => V - KM * x) (-KM) x) ∧
      V - KM * 0 = V ∧
      (∀ x : ℝ, V - KM * x = 0 ↔ x = V / KM)

end WantedExt.Biology.EadieHofsteeWanted
