/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.CyclicExcedanceEGF
public import MathlibExt.Combinatorics.Enumerative.GeneralizedEulerianUnimodal

/-!
# Generalized Eulerian polynomials with a nonnegative gamma vector

Statements from Pasquale Petrullo and Domenico Senato, *Generalized Eulerian Polynomials with a
Nonnegative Gamma Vector*, Journal of Integer Sequences 27 (2024), Article 24.1.5.

The paper treats `q, t, x, y` as indeterminates over `ℚ`; here they are rational numbers
(a polynomial identity over `ℚ` is equivalent to the identity at all rational points), and
the generating function `((x - y) / (x e^(yz) - y e^(xz)))^q e^((x+y)qtz)` is formed for
`x ≠ y`, where its denominator has nonzero constant term. Permutations of `Fin n` are
zero-indexed; excedances `w(i) > i` are `MetaMathlibExt.excedanceCount`, and the
`n`-cycles (all points in one cycle, so the identity of `Fin 1` counts) are those counted by
`MetaMathlibExt.circularEulerian`. The cycle count `cyc(w)` (fixed points included) is
`MetaMathlibExt.cycleQuotientCount` and `fix(w)` is `Fintype.card (Function.fixedPoints w)`.
-/

namespace MetaMathlibExt

open PowerSeries

@[expose] public section

end

end MetaMathlibExt
