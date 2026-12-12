/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Languages.TransportedStars
public meta import CSLibExt.Computability.Languages.TransportedStars

open TransportedStars
open scoped Computability
private def a : Language Bool := {[false,true]}
private def b : Language Bool := {[false]}
private def c : Language Bool := {[true,false]}
private theorem moved : a*b = b*c := by
  ext w; constructor
  · rintro ⟨u,hu,v,hv,rfl⟩; have h₁ : u = [false,true] := hu; have h₂ : v = [false] := hv
    subst u v; exact ⟨[false],rfl,[true,false],rfl,rfl⟩
  · rintro ⟨u,hu,v,hv,rfl⟩; have h₁ : u = [false] := hu; have h₂ : v = [true,false] := hv
    subst u v; exact ⟨[false,true],rfl,[false],rfl,rfl⟩
example : a^3*b*c^2 = b*c^5 := counted a b c moved 3 2
example : a∗ * b * c∗ = b*c∗ := (transport a b c moved).2.symm
example (L : Language Bool) : L∗ * (0 : Language Bool) = 0 := by simp
