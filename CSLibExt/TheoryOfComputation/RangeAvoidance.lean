/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Circuit.Basic
public import CSLibExt.Computability.Complexity.SearchProblems
public import Mathlib.Data.List.OfFn
public import Mathlib.Logic.Function.DependsOn
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card

/-!
# Range avoidance and its circuit-class restrictions are total on valid instances

A `Cslib.RangeAvoidanceWanted.AvoidInstance` packages a circuit with its input and output
lengths; a `Cslib.RangeAvoidanceWanted.CircuitClass` indexes circuit classes by input and
output count; `Cslib.RangeAvoidanceWanted.OutputsIn` says each output coordinate is computed
by a single-output circuit in the class; `Cslib.RangeAvoidanceWanted.ValidAnswer` says an
`m`-bit string lies outside the circuit's image; `Cslib.RangeAvoidanceWanted.classAvoid` is
the Boolean-valued search relation for `𝒞`-Avoid under a chosen circuit encoding;
`Cslib.RangeAvoidanceWanted.avoid` is its unrestricted instance; and
`Cslib.RangeAvoidanceWanted.nc0Class` is the class of `NC⁰_k` circuits, whose every output
depends on at most `k` inputs. The main result,
`Cslib.RangeAvoidanceWanted.range_avoidance_total`, shows `𝒞`-Avoid has an answer on
every valid instance: the image has at most `2 ^ n` elements while the output space has
`2 ^ m` elements.

Sources: R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou,
"Total Functions in the Polynomial Hierarchy", ITCS 2021, LIPIcs 185, Section 2 (the problem
Empty); O. Korten, "The Hardest Explicit Construction", FOCS 2021, arXiv:2106.00875,
Definition 3; H. Ren, R. Santhanam and Z. Wang, "On the Range Avoidance Problem for
Circuits", FOCS 2022, ECCC TR22-048, Problem 1.1, Section 1.1 (Question 1.3) and
Section 1.3.3.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.RangeAvoidanceWanted

open Cslib.Circuits Cslib.SearchProblemsWanted
open MetaMathlibExt MetaMathlibExt.BitstringEncoding

/-- A circuit together with its input and output lengths, before checking positive stretch. -/
structure AvoidInstance (σ : Signature.{0}) where
  n : ℕ
  m : ℕ
  circuit : Circuit σ n m

/-- A circuit class, indexed by the numbers of inputs and outputs. -/
abbrev CircuitClass (σ : Signature.{0}) := ∀ n m : ℕ, Set (Circuit σ n m)

/-- Each output coordinate is computed by a single-output circuit in the given class. -/
def OutputsIn {σ : Signature.{0}} (ι : Interpretation σ Bool) (𝒞 : CircuitClass σ)
    {n m : ℕ} (C : Circuit σ n m) : Prop :=
  ∀ j : Fin m, ∃ D : Circuit σ n 1,
    D ∈ 𝒞 n 1 ∧ D.Computes ι (single (fun x => C.eval ι x j))

/-- An answer is an `m`-bit string outside the image of the circuit. Coordinates are listed
in increasing order by `List.ofFn`. -/
def ValidAnswer {σ : Signature.{0}} (ι : Interpretation σ Bool)
    (I : AvoidInstance σ) (y : List Bool) : Prop :=
  y.length = I.m ∧ ∀ x : Fin I.n → Bool, List.ofFn (I.circuit.eval ι x) ≠ y

/-- The Boolean-valued search relation for `𝒞`-Avoid under a chosen circuit encoding.
Malformed strings, nonpositive stretch, and circuits outside the restriction have no answers.
Answers use their raw bits, rather than the self-delimiting encoding of `List Bool`.
No efficiency assumption on the encoding or class membership is imposed. -/
noncomputable def classAvoid {σ : Signature.{0}} (ι : Interpretation σ Bool)
    (𝒞 : CircuitClass σ) [BitstringEncoding (AvoidInstance σ)] : SearchRel := by
  classical
  exact fun s y =>
    match bitDecode (α := AvoidInstance σ) s with
    | none => false
    | some I => decide (I.n < I.m ∧ OutputsIn ι 𝒞 I.circuit ∧ ValidAnswer ι I y)

/-- Avoid is the unrestricted instance of `classAvoid`. -/
noncomputable def avoid {σ : Signature.{0}} (ι : Interpretation σ Bool)
    [BitstringEncoding (AvoidInstance σ)] : SearchRel :=
  classAvoid ι (fun _ _ => Set.univ)

/-- For a fixed `k`, each output of an `NC⁰_k` circuit depends semantically on at most `k`
input coordinates. The supporting set is chosen separately for each output. -/
def nc0Class {σ : Signature.{0}} (ι : Interpretation σ Bool) (k : ℕ) : CircuitClass σ :=
  fun n m => { C | ∀ j : Fin m, ∃ S : Finset (Fin n),
    S.card ≤ k ∧ DependsOn (fun x => C.eval ι x j) (S : Set (Fin n)) }

/-- Every stretched circuit has an answer: the image of `I.circuit.eval ι` misses some
`m`-bit string, since there are at most `2 ^ I.n` outputs but `2 ^ I.m` such strings. -/
private theorem exists_validAnswer {σ : Signature.{0}} (ι : Interpretation σ Bool)
    (I : AvoidInstance σ) (hstretch : I.n < I.m) :
    ∃ y : List Bool, ValidAnswer ι I y := by
  classical
  have hcard_lt : Fintype.card (Fin I.n → Bool) < Fintype.card (Fin I.m → Bool) := by
    simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
    exact (Nat.pow_lt_pow_iff_right (by decide)).mpr hstretch
  have hns : ¬ Function.Surjective (I.circuit.eval ι) := fun h =>
    absurd (Fintype.card_le_of_surjective _ h) (not_le.mpr hcard_lt)
  obtain ⟨z, hz⟩ : ∃ z : Fin I.m → Bool, ∀ x, I.circuit.eval ι x ≠ z := by
    obtain ⟨z, hz⟩ := not_forall.mp hns
    exact ⟨z, fun x hx => hz ⟨x, hx⟩⟩
  refine ⟨List.ofFn z, List.length_ofFn, fun x hx => hz x ?_⟩
  exact List.ofFn_injective hx

/-- **Range avoidance and its circuit-class restrictions are total on valid instances.**
Given an encoded Boolean circuit with `n < m`, whose every output bit is computed by a
circuit in `𝒞`, `𝒞`-Avoid has an `m`-bit answer different from every circuit output.
The image has at most `2^n` elements, while the output space has `2^m` elements.
Taking `𝒞 n m = Set.univ` gives Avoid; taking `𝒞 = nc0Class ι k` for fixed `k` gives
`NC⁰_k`-Avoid.

The gate basis and its Boolean interpretation are parameters, as is a bitstring encoding
of circuits. Nullary constant gates are permitted, and no positive-input assumption is made.
The minimal-stretch case `m = n + 1` is included; the sources identify it as the hardest case.

Sources: R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou,
"Total Functions in the Polynomial Hierarchy", ITCS 2021, LIPIcs 185, Section 2 (the problem
Empty); O. Korten, "The Hardest Explicit Construction", FOCS 2021, arXiv:2106.00875,
Definition 3; H. Ren, R. Santhanam and Z. Wang, "On the Range Avoidance Problem for
Circuits", FOCS 2022, ECCC TR22-048, Problem 1.1, Section 1.1 (Question 1.3) and
Section 1.3.3. -/
public theorem range_avoidance_total {σ : Signature.{0}}
    (ι : Interpretation σ Bool) (𝒞 : CircuitClass σ)
    [BitstringEncoding (AvoidInstance σ)] (s : List Bool) (I : AvoidInstance σ)
    (hdecode : bitDecode s = some I) (hstretch : I.n < I.m)
    (hclass : OutputsIn ι 𝒞 I.circuit) :
    ∃ y : List Bool, classAvoid ι 𝒞 s y = true := by
  classical
  obtain ⟨y, hy⟩ := exists_validAnswer ι I hstretch
  refine ⟨y, ?_⟩
  have hunfold : classAvoid ι 𝒞 s y
      = decide (I.n < I.m ∧ OutputsIn ι 𝒞 I.circuit ∧ ValidAnswer ι I y) := by
    simp only [classAvoid, hdecode]
  rw [hunfold, decide_eq_true_eq]
  exact ⟨hstretch, hclass, hy⟩

end Cslib.RangeAvoidanceWanted
