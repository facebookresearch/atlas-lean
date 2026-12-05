/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.Spherical.SphericalCodeMaximumAndRate

/-!
# The kissing number in dimension three

The largest spherical code in `ℝ^3` at inner-product cutoff `1/2`, that is, the largest set of
unit vectors with pairwise angular separation at least `π / 3`, has `12` points: at most
twelve unit balls can touch a central unit ball without overlapping. The statement uses
`MathlibExt.Geometry.SphericalCode.sphericalCodeMaximum`; its proof is deferred.

## References

* K. Schütte and B. L. van der Waerden, *Das Problem der dreizehn Kugeln*, Math. Ann. **125**
  (1953), 325–334.
* S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and A. Nixon, *Single-cell 3D genome
  reconstruction in the haploid setting using rigidity theory*, arXiv:2407.10700 (2024),
  proof of Lemma 3.3.
-/

@[expose] public section

namespace MathlibExt.Geometry.KissingNumberThreeWanted

/-- **The kissing number in dimension three is twelve.** The supremum of the sizes of the
finite sets of unit vectors in `ℝ^3` whose distinct members have inner product at most `1/2`
is `12`: `sphericalCodeMaximum 3 (1 / 2) = 12`.

Source: K. Schütte and B. L. van der Waerden, *Das Problem der dreizehn Kugeln*, Math. Ann.
**125** (1953), 325–334, as cited in S. Dewar, G. Grasegger, K. Kubjas, F. Mohammadi and
A. Nixon, arXiv:2407.10700 (2024), proof of Lemma 3.3. -/
public theorem_wanted sphericalCodeMaximum_three_half :
    MathlibExt.Geometry.SphericalCode.sphericalCodeMaximum 3 (1 / 2) = 12

end MathlibExt.Geometry.KissingNumberThreeWanted
