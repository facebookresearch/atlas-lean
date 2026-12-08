/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.CSSCode
public import CSLibExt.Coding.CliffordGroup
public import MathlibExt.Quantum.PauliExpansion
public import Mathlib.Analysis.Complex.Trigonometric
public import CSLibExt.QuantumInformation.PauliConjugation

@[expose] public section

open scoped Matrix
open Cslib.CodingTheory
open Cslib.CodingTheory.CSS Cslib.CodingTheory.Clifford

namespace MathlibExt.QuantumInformation.PauliConjugationWanted

local notation "MQ" n => Matrix (Fin n → ZMod 2) (Fin n → ZMod 2) ℂ
local notation "UQ" n => Matrix.unitaryGroup (Fin n → ZMod 2) ℂ

end MathlibExt.QuantumInformation.PauliConjugationWanted
