/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.FiniteCodeSuffixSafety
public meta import CSLibExt.Computability.Languages.FiniteCodeSuffixSafety

open CodeSuffix
private def C : Finset (List Bool) := {[false],[false,true],[true]}
example : Initial C [true] := ⟨[false],by decide,[false,true],by decide,by decide,rfl⟩
example : Step C [true] [] := ⟨[true],by decide,Or.inl rfl⟩
example : ¬InformationTheory.IsUniquelyDecodable (C : Set (List Bool)) := by
  apply ((criterion C (by decide)).1).2; refine ⟨[true],?_,Relation.ReflTransGen.single ?_⟩
  · exact ⟨[false],by decide,[false,true],by decide,by decide,rfl⟩
  · exact ⟨[true],by decide,Or.inl rfl⟩
