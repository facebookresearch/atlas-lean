/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Combinatorics.EndpointMapMultigraph.ModularBicycles
import Mathlib.Data.Fin.VecNotation

open EndpointMapMultigraph EndpointMapMultigraph.FiniteMultigraph.ModularBicycles Finset

-- C₄ has four Jacobian classes but only two killed by 2. There is no nonzero
-- class killed by 3. The dimension statements use the actual bicycle vector spaces.
example : Nat.card (Jacobian (circuit 4)) = 4 :=
  (Nat.card_congr (circuitJacobian 4).toEquiv).symm.trans
    (Nat.card_eq_fintype_card.trans (ZMod.card 4))
example : Nat.card (Submodule.torsionBy ℤ (Jacobian (circuit 4)) 2) = 2 := by
  simpa using circuit_prime_card 4 2
example : Nat.card (Submodule.torsionBy ℤ (Jacobian (circuit 4)) 3) = 1 := by
  simpa using circuit_prime_card 4 3
example : Module.finrank (ZMod 2) (bicycles (circuit 4) 2) = 1 ∧
    Module.finrank (ZMod 3) (bicycles (circuit 4) 3) = 0 := by
  constructor <;> rw [circuit_finrank] <;> decide

private def potential (v : ZMod 4) : ZMod 2 := v.val
private theorem harmonic : ∀ v : ZMod 4, lap (circuit 4) (ZMod 2) potential v = 0 := by
  decide +kernel
private def alt : Harmonic (circuit 4) 2 := ⟨potential, funext harmonic⟩
private def unitFlow : bicycles (circuit 4) 2 :=
  ⟨fun _ => 1, (check_iff ..).mp (by decide +kernel)⟩

-- Lift the alternating potential to (0,1,0,1). Its Laplacian divided by two is
-- (−1,1,−1,1), a representative of the unique nonzero class killed by 2.
example : ∀ v : ZMod 4, liftDivisor (circuit 4) alt v = if v.val % 2 = 0 then -1 else 1 := by
  decide +kernel
private theorem identifies :
    (bicycleEquiv (circuit 4) (by decide : 0 < 2) (circuit_connected 4) unitFlow).val =
      classMap (circuit 4) (lifted (circuit 4) alt) := by
  have e : harmonicEquiv (circuit 4) 2 (circuit_connected 4).preconnected
      ((constants (circuit 4) 2).mkQ alt) = unitFlow := by
    apply Subtype.ext; rw [harmonicEquiv_apply]; decide +kernel
  rw [← e]; exact lift_class ..
example : classMap (circuit 4) (lifted (circuit 4) alt) ≠ 0 := by
  rw [← identifies]; intro eq
  have zero := (bicycleEquiv (circuit 4) (by decide : 0 < 2) (circuit_connected 4)).injective
    ((Subtype.ext eq).trans (map_zero _).symm)
  exact (by decide : (1 : ZMod 2) ≠ 0) (congrFun (congrArg Subtype.val zero) (0 : ZMod 4))

-- Two parallel edges stay distinct; a single selected edge is not a circulation.
example : check (circuit 2) 2 (fun _ => 1) = true := by decide +kernel
example : check (circuit 2) 2 (fun i => if i = 0 then 1 else 0) = false := by decide +kernel

-- In characteristic three, reversing just one triangle edge changes its sign.
-- The all-ones circulation no longer works with the old coordinates.
private abbrev flipped := reorient (circuit 3) {0}
example : check flipped 3 (fun e => if e = 0 then -1 else 1) = true := by decide +kernel
example : check flipped 3 (fun _ => 1) = false := by decide +kernel

-- A noncyclic example: on K₄ the mod-2 bicycles have four labeled edge vectors,
-- not one per harmonic potential. This checks both equations over all six edges.
private abbrev tetra : FiniteMultigraph where
  Vertex := Fin 4
  Edge := Fin 6
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := ![0, 0, 0, 1, 1, 2]
  end₂ := ![1, 2, 3, 2, 3, 3]
private theorem tetra_count : (univ.filter (fun x => check tetra 2 x)).card = 4 := by
  decide +kernel
private theorem tetra_connected : (underlyingGraph tetra.end₁ tetra.end₂).Connected := by
  have edges : ∀ u v : Fin 4, u ≠ v → ∃ e : Fin 6,
      (tetra.end₁ e = u ∧ tetra.end₂ e = v) ∨ (tetra.end₁ e = v ∧ tetra.end₂ e = u) := by
    decide +kernel
  let _ : Nonempty tetra.Vertex := ⟨(0 : Fin 4)⟩
  refine ⟨fun u v => ?_⟩; by_cases eq : u = v
  · exact eq ▸ SimpleGraph.Reachable.refl _
  · exact ((underlyingGraph_adj _ _).mpr ⟨eq, edges u v eq⟩).reachable
example : Nat.card (Submodule.torsionBy ℤ (Jacobian tetra) 2) = 4 :=
  (count_killed tetra 2 tetra_connected).trans tetra_count

-- On two isolated vertices there are nonconstant harmonic potentials with zero
-- gradient. Dividing by global constants cannot give an injective gradient map.
private abbrev twoIslands : FiniteMultigraph where
  Vertex := Fin 2
  Edge := Fin 0
  vertexFintype := inferInstance
  edgeFintype := inferInstance
  vertexDecEq := inferInstance
  edgeDecEq := inferInstance
  end₁ := Fin.elim0
  end₂ := Fin.elim0

private def separated : Harmonic twoIslands 2 :=
  ⟨![0, 1], funext ((by decide +kernel) : ∀ v : Fin 2, lap twoIslands (ZMod 2) ![0, 1] v = 0)⟩

example : gradient twoIslands (ZMod 2) separated.val = 0 ∧
    (constants twoIslands 2).mkQ separated ≠ 0 := by
  refine ⟨funext (fun e => Fin.elim0 e), ?_⟩
  intro h
  have mem := (Submodule.Quotient.mk_eq_zero (constants twoIslands 2)).mp h
  have eq := (show ∀ u v, separated.val u = separated.val v from mem) 0 1
  exact (by decide : (0 : ZMod 2) ≠ 1) eq

-- Composite modulus: on C₄ modulo 6 the constant 3 is a bicycle, but 1 is not.
-- Thus nonzero bicycles are possible even though 6 does not divide the cycle length.
example : (fun _ : ZMod 4 => (3 : ZMod 6)) ∈ bicycles (circuit 4) 6 ∧
    (fun _ : ZMod 4 => (1 : ZMod 6)) ∉ bicycles (circuit 4) 6 := by
  rw [circuit_iff, circuit_iff]
  decide

-- At modulus zero the certificate equation Lf = mD no longer determines a class:
-- f = 0 would pair the zero edge vector with every degree-zero divisor class.
example (G : FiniteMultigraph) (D : degreeZero G) : Represents G 0 0 (classMap G D) := by
  refine ⟨0, D, ?_, ?_, rfl⟩
  · intro e; simp
  · simp
