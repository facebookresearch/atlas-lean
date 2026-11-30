/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
The Meta notice above covers ATLAS integration changes.
Original upstream code retains its original license notices below.
-/

/-
Adapted from google-deepmind/formal-conjectures.
Immutable upstream URLs and hashes are recorded in provenance/open-conjectures.json.
The formal-math port converts theorem targets to propositions and adapts APIs.
ATLAS restores original notices and maps adapter imports; original licenses are in
OpenConjectures/LICENSES/.
-/

/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

/-
# The Birch and Swinnerton-Dyer conjecture
-/
module

public import Mathlib.AlgebraicGeometry.EllipticCurve.LFunction
public import Mathlib.AlgebraicGeometry.EllipticCurve.Weierstrass
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Meromorphic.Basic
public import Mathlib.Analysis.Meromorphic.Order
public import Mathlib.GroupTheory.Torsion
public import Mathlib.NumberTheory.NumberField.Basic

@[expose] public section

namespace OpenConjectures.NumberTheory.BirchSwinnertonDyer

/-! Source record `FC-BirchSwinnertonDyer`, ported from FormalConjectures
`Millennium/BSD.lean`. The Birch and Swinnerton-Dyer conjecture: a
meromorphic continuation of the $L$-series of an elliptic curve over a number
field has order $\operatorname{rank} E(K)$ at $s = 1$. The rank is
`AddCommGroup.freeRank`, requiring finite generation (Mordell–Weil, absent
from Mathlib), which appears as a hypothesis. Proved API lemmas are omitted.
Status: open (Clay Millennium Problems listing; reviewed 2026-10-05). -/

/-- `L` is an $L$-function of `E`: it is meromorphic on $\mathbb{C}$ and agrees
with the $L$-series of `E` on $\operatorname{Re} s > 3/2$, where that series
converges. Meromorphy is all that is needed to state BSD. -/
def IsLFunction {K : Type*} [Field K] [NumberField K] (E : WeierstrassCurve K)
    (L : ℂ → ℂ) : Prop :=
  Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- `L` is a holomorphic $L$-function of `E`: it is entire and agrees with the
$L$-series of `E` on $\operatorname{Re} s > 3/2$. This is the continuation
Hasse and Weil conjectured. -/
def IsHolomorphicLFunction {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

/-- **Weak Hasse–Weil conjecture**: the $L$-series of an elliptic curve over a
number field has a meromorphic continuation to the whole plane. -/
def exists_isLFunction {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) [E.IsElliptic] : Prop :=
  ∃ L, IsLFunction E L

/-- **Hasse–Weil conjecture**: the $L$-series of an elliptic curve over a number
field has a holomorphic continuation to the whole plane. -/
def exists_isHolomorphicLFunction {K : Type*} [Field K] [NumberField K]
    (E : WeierstrassCurve K) [E.IsElliptic] : Prop :=
  ∃ L, IsHolomorphicLFunction E L

/-- The **weak Birch and Swinnerton-Dyer conjecture** for a number field $K$:
for every elliptic curve $E$ over $K$, a meromorphic continuation of its
$L$-series has order $\operatorname{rank}_{\mathbb{Z}} E(K)$ at $s = 1$. -/
def Weak (K : Type*) [Field K] [NumberField K] [DecidableEq K] : Prop :=
  ∀ (E : WeierstrassCurve K) [E.IsElliptic] [AddGroup.FG E.toAffine.Point]
    (L : ℂ → ℂ),
    IsLFunction E L → meromorphicOrderAt L 1 = AddCommGroup.freeRank E.toAffine.Point

/-- **Weak Birch and Swinnerton-Dyer conjecture**. -/
def weak_birch_swinnerton_dyer_conjecture
    (K : Type*) [Field K] [NumberField K] [DecidableEq K] : Prop :=
  Weak K

/-- The **weak Birch and Swinnerton-Dyer conjecture** over $\mathbb{Q}$,
a Clay Millennium Prize Problem. -/
def weak_birch_swinnerton_dyer_conjecture_rat : Prop := Weak ℚ

end OpenConjectures.NumberTheory.BirchSwinnertonDyer
