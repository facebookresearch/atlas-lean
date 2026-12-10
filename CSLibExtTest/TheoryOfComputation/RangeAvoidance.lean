/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.RangeAvoidance

/-!
# Tests for range avoidance totality

Unrestricted range avoidance (`𝒞` the class of all circuits) is total on valid instances,
both as `𝒞`-Avoid and as `avoid`, and the minimal-stretch case `m = n + 1` applies to a
concrete one-input two-output wiring circuit. In both cases every output coordinate is
computed by a single-output circuit in the class, obtained by selecting that coordinate.
The `NC⁰₁` restriction is total on the same wiring circuit, whose every output reads only
input `0`, and the wiring circuit is shown to miss the concrete answer `[true, false]`.
-/

open Cslib.RangeAvoidanceWanted
open Cslib.Circuits
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

namespace CSLibExtTest.TheoryOfComputation.RangeAvoidance

/-- Every circuit's outputs lie in the unrestricted class: coordinate `j` is computed by the
single-output circuit selecting output `j`. -/
private theorem outputsIn_univ {σ : Signature.{0}} (ι : Interpretation σ Bool) {n m : ℕ}
    (C : Circuit σ n m) : OutputsIn ι (fun _ _ => Set.univ) C := by
  intro j
  refine ⟨C.comapOutputs (fun _ => j), Set.mem_univ _, ?_⟩
  intro x
  funext k
  simp

example {σ : Signature.{0}} (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)] (s : List Bool) (I : AvoidInstance σ)
    (hdecode : bitDecode s = some I) (hstretch : I.n < I.m) :
    ∃ y : List Bool, classAvoid ι (fun _ _ => Set.univ) s y = true :=
  range_avoidance_total ι _ s I hdecode hstretch (outputsIn_univ ι I.circuit)

example {σ : Signature.{0}} (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)] (s : List Bool) (I : AvoidInstance σ)
    (hdecode : bitDecode s = some I) (hstretch : I.n < I.m) :
    ∃ y : List Bool, avoid ι s y = true :=
  range_avoidance_total ι _ s I hdecode hstretch (outputsIn_univ ι I.circuit)

example {σ : Signature.{0}} (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)] (s : List Bool) (I : AvoidInstance σ)
    (hdecode : bitDecode s = some I)
    (hI : I = ⟨1, 2, Circuit.wiring σ fun _ => 0⟩) :
    ∃ y : List Bool, classAvoid ι (fun _ _ => Set.univ) s y = true := by
  subst hI
  refine range_avoidance_total ι _ s _ hdecode ?_ (outputsIn_univ ι _)
  change (1:ℕ) < 2
  decide

/-- The duplicating wiring circuit lies in `NC⁰₁`: each output reads only input `0`. -/
private theorem outputsIn_nc0_wiring {σ : Signature.{0}} (ι : Interpretation σ Bool) :
    OutputsIn ι (nc0Class ι 1) (Circuit.wiring σ fun _ : Fin 2 => (0 : Fin 1)) := by
  intro j
  refine ⟨(Circuit.wiring σ fun _ : Fin 2 => (0 : Fin 1)).comapOutputs (fun _ => j), ?_, ?_⟩
  · intro j'
    refine ⟨{0}, by simp, ?_⟩
    intro x y h
    have h0 : x 0 = y 0 := h 0 (by simp)
    simp only [Circuit.eval_comapOutputs, Circuit.eval_wiring, Function.comp_apply]
    exact h0
  · intro x
    funext k
    simp

example {σ : Signature.{0}} (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)] (s : List Bool) (I : AvoidInstance σ)
    (hdecode : bitDecode s = some I)
    (hI : I = ⟨1, 2, Circuit.wiring σ fun _ => 0⟩) :
    ∃ y : List Bool, classAvoid ι (nc0Class ι 1) s y = true := by
  subst hI
  refine range_avoidance_total ι _ s _ hdecode ?_ (outputsIn_nc0_wiring ι)
  change (1:ℕ) < 2
  decide

/-- The duplicating wiring circuit misses `[true, false]`: both outputs equal the input. -/
private theorem wiring_misses {σ : Signature.{0}} (ι : Interpretation σ Bool)
    (C : Circuit σ 1 2) (hC : C = Circuit.wiring σ fun _ => 0) :
    ∀ x : Fin 1 → Bool, List.ofFn (C.eval ι x) ≠ [true, false] := by
  subst hC
  intro x hx
  rw [Circuit.eval_wiring] at hx
  change List.ofFn (fun _ => x 0) = [true, false] at hx
  rw [List.ofFn_const] at hx
  cases hx0 : x 0 <;> rw [hx0] at hx <;> exact absurd hx (by decide)

example {σ : Signature.{0}} (ι : Interpretation σ Bool) :
    ValidAnswer ι ⟨1, 2, Circuit.wiring σ fun _ => 0⟩ [true, false] :=
  ⟨rfl, wiring_misses ι _ rfl⟩

end CSLibExtTest.TheoryOfComputation.RangeAvoidance
