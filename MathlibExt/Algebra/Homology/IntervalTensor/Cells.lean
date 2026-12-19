/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Homotopy
import Mathlib.Tactic

/-!
# Cells of the interval tensored with a chain complex
-/

@[expose] public noncomputable section
open CategoryTheory HomologicalComplex
open scoped TensorProduct
namespace ChainComplex.IntervalTensor
universe u
variable (R : Type u) [CommRing R]

abbrev cells : ℕ → ModuleCat.{u} R
  | 0 => ModuleCat.of R (R × R)
  | 1 => ModuleCat.of R R
  | _ + 2 => ModuleCat.of R (Fin 0 → R)

def boundary : ∀ n, cells R (n + 1) ⟶ cells R n
  | 0 => ModuleCat.ofHom (LinearMap.inr R R R - LinearMap.inl R R R)
  | _ + 1 => 0

/-- **The cellular interval has differential equal to the last vertex minus the first.**
Over a commutative ring $R$, take two vertices in degree zero and one oriented edge in degree
one. The boundary of the edge is the second vertex minus the first. All higher terms vanish.

Source: Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§3.B, Exercise 2, printed p. 280, specifies the integral interval in the exercise posing the
chain-map correspondence. The coefficient-ring version is derived here. -/
abbrev interval : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (cells R) (boundary R) (fun n => by change (0 : _ ⟶ _) ≫ _ = 0; simp)

abbrev tensor (C : ChainComplex (ModuleCat.{u} R) ℕ) := tensorObj (interval R) C

def point : Bool → (interval R).X 0
  | false => ((1 : R), (0 : R))
  | true => ((0 : R), (1 : R))

variable {R} (C : ChainComplex (ModuleCat.{u} R) ℕ)

def vertex (b : Bool) (n : ℕ) : C.X n ⟶ (tensor R C).X n :=
  ModuleCat.ofHom (TensorProduct.mk R _ _ (point R b)) ≫
    ιTensorObj (interval R) C 0 n n (Nat.zero_add n)

def edge (n : ℕ) : C.X n ⟶ (tensor R C).X (n + 1) :=
  ModuleCat.ofHom (TensorProduct.mk R _ _ (1 : R)) ≫
    ιTensorObj (interval R) C 1 n (n + 1) (Nat.add_comm 1 n)

lemma vertex_apply (b : Bool) (n : ℕ) (x : C.X n) : vertex C b n x =
    ιTensorObj (interval R) C 0 n n (Nat.zero_add n) (point R b ⊗ₜ[R] x) := rfl

lemma edge_apply (n : ℕ) (x : C.X n) : edge C n x =
    ιTensorObj (interval R) C 1 n (n + 1) (Nat.add_comm 1 n) ((1 : R) ⊗ₜ[R] x) := rfl

end ChainComplex.IntervalTensor
