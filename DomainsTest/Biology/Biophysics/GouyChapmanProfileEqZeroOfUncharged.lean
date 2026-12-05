/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Biophysics.GouyChapmanProfileEqZeroOfUncharged

/-!
# Tests for the uncharged Gouy–Chapman surface

Applies the uncharged-surface theorem to positive physical parameters and a nonzero distance,
checking the reduced charge, branch parameter, and profile.

Sources: G. Gouy, "Sur la constitution de la charge électrique à la surface d'un électrolyte",
Journal de Physique Théorique et Appliquée 9 (1910) 457–468;
D. L. Chapman, "A contribution to the theory of electrocapillarity", Philosophical Magazine 25
(1913) 475–481; A. Tokmakoff, *Concepts in Biophysical Chemistry*
(open textbook, University of Chicago, LibreTexts), Section 6.7 (the derivation stated here).
-/

namespace DomainsTest.Biology.Biophysics.GouyChapmanProfileEqZeroOfUncharged

open WantedExt.Biology.Biophysics.GouyChapmanWanted

example : reducedCharge 1 2 3 4 5 0 = 0 :=
  (profile_eq_zero_of_uncharged 1 2 3 4 5).1

example :
    reducedCharge 1 2 3 4 5 0 / (2 + Real.sqrt (4 + reducedCharge 1 2 3 4 5 0 ^ 2)) = 0 :=
  (profile_eq_zero_of_uncharged 1 2 3 4 5).2.1

example : gcProfile 0 6 = 0 :=
  (profile_eq_zero_of_uncharged 1 2 3 4 5).2.2 6

end DomainsTest.Biology.Biophysics.GouyChapmanProfileEqZeroOfUncharged
