/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Circuit.WitnessCode
meta import CSLibExt.Computability.Circuit.WitnessCode

/-! # Shared wires, encoded lengths, malformed guesses and input-dependent witnesses -/

open Cslib.Circuit.WitnessCode Cslib.Logic.PL
private abbrev A := Fin 1 ⊕ Fin 2
private def extCircuit (i : ℕ) : Decision A := if i = 0 then
    ⟨[(.input (.inl 0),.input (.inl 0))],.gate 0⟩
  else ⟨[(.input (.inl 0),.input (.inr 0)),(.gate 0,.gate 0)],.gate 1⟩
private def eqv {A} (p q : Proposition A) : Proposition A := .and (.imp p q) (.imp q p)
-- w₀ = x, w₁ = ¬w₀.
private def matrix : Proposition A := .and (eqv (.atom (.inl 0)) (.atom (.inr 0)))
  (eqv (.atom (.inr 1)) (.imp (.atom (.inr 0)) .falsum))
private def net := synthesize extCircuit
private def witnessBytes := encode net
#guard net.1.length == 5
#guard outputs net (fun _ => true) == [true,false]
#guard outputs net (fun _ => false) == [false,true]
#guard witnessBytes.length == 102
#guard checkCode matrix 5 witnessBytes (fun _ => false)
#guard checkCode matrix 5 witnessBytes (fun _ => true)
#guard !(checkCode matrix 4 witnessBytes (fun _ => true))
#guard !(checkCode matrix 5 (witnessBytes.dropLast) (fun _ => true))
#guard paddedCheck matrix 6 (witnessBytes ++ [true,false,true]) (fun _ => false)
#guard !(paddedCheck matrix 6 (List.replicate 10 true) (fun _ => true))
-- A perfectly valid circuit for the constant witness cannot certify both universal inputs.
private def fake := encode (n := 1) ([],[.fixed true,.fixed false])
#guard checkCode matrix 5 fake (fun _ => true)
#guard !(checkCode matrix 5 fake (fun _ => false))
