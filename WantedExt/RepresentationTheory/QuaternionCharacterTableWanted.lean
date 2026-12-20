/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.Basic.Complex.Basic
public import MathlibExt.GroupTheory.BurnsidePaqbReduction
public import MathlibExt.GroupTheory.BurnsidePaqb.CharacterOrthogonality

@[expose] public section

namespace WantedExt.RepresentationTheory.QuaternionCharacterTableWanted

def qNegOne : QuaternionGroup 2 := QuaternionGroup.a 2

def qI : QuaternionGroup 2 := QuaternionGroup.a 1

def qJ : QuaternionGroup 2 := QuaternionGroup.xa 0

def qK : QuaternionGroup 2 := QuaternionGroup.xa 3

/-- **Character table of the quaternion group $Q_8$.** Let $Q_8$ be the quaternion group
of order $8$, $Q_8 = \{\pm 1, \pm i, \pm j, \pm k\}$, in which $-1$ is central with
$(-1)^2 = 1$, $i^2 = j^2 = k^2 = -1$, and $ij = -ji = k$, $jk = -kj = i$,
$ki = -ik = j$. Then $Q_8$ has exactly five isomorphism classes of simple
finite-dimensional complex representations. Its five conjugacy classes are $\{1\}$,
$\{-1\}$, $\{\pm i\}$, $\{\pm j\}$ and $\{\pm k\}$, of sizes $1$, $1$, $2$, $2$ and $2$,
represented by $1$, $-1$, $i$, $j$ and $k$. The five irreducible characters take, at
$(1, -1, i, j, k)$, the values $(1, 1, 1, 1, 1)$, $(1, 1, 1, -1, -1)$,
$(1, 1, -1, 1, -1)$, $(1, 1, -1, -1, 1)$ and $(2, -2, 0, 0, 0)$.

Sources: P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob and
E. Yudovina, _Introduction to representation theory_, arXiv:0901.0827v5, Example 3.15,
p. 41; §3.3, pp. 35–36. -/
public theorem_wanted quaternion_character_table :
    Fintype.card (QuaternionGroup 2) = 8 ∧
    (Finset.univ : Finset (QuaternionGroup 2)) =
      {1, qNegOne, qI, qNegOne * qI, qJ, qNegOne * qJ, qK, qNegOne * qK} ∧
    qNegOne ^ 2 = 1 ∧
    qI ^ 2 = qNegOne ∧ qJ ^ 2 = qNegOne ∧ qK ^ 2 = qNegOne ∧
    (∀ g : QuaternionGroup 2, g * qNegOne = qNegOne * g) ∧
    qI * qJ = qK ∧ qNegOne * (qJ * qI) = qK ∧
    qJ * qK = qI ∧ qNegOne * (qK * qJ) = qI ∧
    qK * qI = qJ ∧ qNegOne * (qI * qK) = qJ ∧
    BurnsidePaqb.conjClass (1 : QuaternionGroup 2) = {1} ∧
    BurnsidePaqb.conjClass qNegOne = {qNegOne} ∧
    BurnsidePaqb.conjClass qI = {qI, qNegOne * qI} ∧
    BurnsidePaqb.conjClass qJ = {qJ, qNegOne * qJ} ∧
    BurnsidePaqb.conjClass qK = {qK, qNegOne * qK} ∧
    (BurnsidePaqb.conjClass (1 : QuaternionGroup 2)).card = 1 ∧
    (BurnsidePaqb.conjClass qNegOne).card = 1 ∧
    (BurnsidePaqb.conjClass qI).card = 2 ∧
    (BurnsidePaqb.conjClass qJ).card = 2 ∧
    (BurnsidePaqb.conjClass qK).card = 2 ∧
    (∀ g : QuaternionGroup 2,
      BurnsidePaqb.conjClass g = BurnsidePaqb.conjClass 1 ∨
      BurnsidePaqb.conjClass g = BurnsidePaqb.conjClass qNegOne ∨
      BurnsidePaqb.conjClass g = BurnsidePaqb.conjClass qI ∨
      BurnsidePaqb.conjClass g = BurnsidePaqb.conjClass qJ ∨
      BurnsidePaqb.conjClass g = BurnsidePaqb.conjClass qK) ∧
    Fintype.card (BurnsidePaqb.Irr (QuaternionGroup 2)) = 5 ∧
    ∃ c1 c2 c3 c4 c5 : BurnsidePaqb.Irr (QuaternionGroup 2),
      c1 ≠ c2 ∧ c1 ≠ c3 ∧ c1 ≠ c4 ∧ c1 ≠ c5 ∧
      c2 ≠ c3 ∧ c2 ≠ c4 ∧ c2 ≠ c5 ∧
      c3 ≠ c4 ∧ c3 ≠ c5 ∧ c4 ≠ c5 ∧
      (∀ c : BurnsidePaqb.Irr (QuaternionGroup 2),
        c = c1 ∨ c = c2 ∨ c = c3 ∨ c = c4 ∨ c = c5) ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c1 1 = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c1 qNegOne = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c1 qI = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c1 qJ = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c1 qK = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c2 1 = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c2 qNegOne = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c2 qI = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c2 qJ = -1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c2 qK = -1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c3 1 = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c3 qNegOne = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c3 qI = -1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c3 qJ = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c3 qK = -1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c4 1 = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c4 qNegOne = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c4 qI = -1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c4 qJ = -1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c4 qK = 1 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c5 1 = 2 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c5 qNegOne = -2 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c5 qI = 0 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c5 qJ = 0 ∧
      BurnsidePaqb.Irr.charFun (QuaternionGroup 2) c5 qK = 0

end WantedExt.RepresentationTheory.QuaternionCharacterTableWanted
