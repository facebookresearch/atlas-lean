/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.LegendreSymbol.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

namespace MetaMathlibExt
namespace DiscriminantCuts

private def impossible (x y : ℤ) := x^2-5945*y^2= -1
private lemma noMinus : ¬ ∃ x y : ℤ, impossible x y := by
  classical
  rintro ⟨x,y,h⟩
  let P (n : ℕ) := ∃ x : ℤ,0≤x ∧ impossible x n
  have ex : ∃ n,P n := by
    use y.natAbs,|x|,abs_nonneg x
    simpa only [impossible,Int.natCast_natAbs,sq_abs] using h
  let k := Nat.find ex
  obtain ⟨a,ha,hp⟩ := Nat.find_spec ex
  change a^2-5945*(k:ℤ)^2= -1 at hp
  have small : k≤81 := by
    by_contra! large
    let u := 79636841*a-5945*1032852*(k:ℤ)
    let v := 79636841*(k:ℤ)-1032852*a
    have eq : u^2-5945*v^2= -1 := by dsimp [u,v]; linear_combination hp
    have K : (82:ℤ)≤k := by exact_mod_cast large
    have K2 : (82:ℤ)^2≤(k:ℤ)^2 := pow_le_pow_left₀ (by decide) K 2
    have hi : (1032852*a)^2<(79636842*(k:ℤ))^2 := by nlinarith only [hp,K2]
    have lo : (79636840*(k:ℤ))^2<(1032852*a)^2 := by nlinarith only [hp,K2]
    have hv : |v|<(k:ℤ) := by
      rw [abs_lt]; dsimp [v]
      have h₁ := (sq_lt_sq₀ (by positivity) (by positivity)).mp hi
      have h₂ := (sq_lt_sq₀ (by positivity) (by positivity)).mp lo
      constructor <;> linarith
    have step : P v.natAbs := ⟨|u|,abs_nonneg _,by simpa [impossible] using eq⟩
    have H := Nat.find_min' ex step; change k≤v.natAbs at H
    apply hv.not_ge
    rw [←Int.natCast_natAbs]
    exact_mod_cast H
  have tab : ∀ i : Fin 82, ¬ IsSquare (5945*(i.val:ℤ)^2-1) := by decide +kernel
  exact tab ⟨k,by omega⟩ ⟨a,by change 5945*(k:ℤ)^2-1=a*a; linarith only [hp]⟩
/-- The three positive prime discriminants in each example. -/
@[expose] public def primes (second : Bool) : Fin 3 → ℕ :=
  if second then ![5,29,41] else ![5,13,17]
private lemma prime (b : Bool) (i : Fin 3) : (primes b i).Prime := by revert b i; decide +kernel
/-- Two distinct prime discriminants are adjacent when the first is a quadratic nonresidue
at the prime given by the second. -/
@[expose] public def edge (b : Bool) (i j : Fin 3) : Bool :=
  decide (i≠j ∧ @legendreSym (primes b j) ⟨by revert b j; decide +kernel⟩ (primes b i)= -1)
/-- A two-colouring for which each vertex has an even number of neighbours of the other colour. -/
@[expose] public def evenCut (b : Bool) (s : Fin 3 → Bool) : Prop :=
  ∀ i, Even (Finset.univ.filter (fun j => edge b i j && decide (s i≠s j))).card
private instance cutDec (b : Bool) (s : Fin 3 → Bool) : Decidable (evenCut b s) := by
  unfold evenCut; infer_instance

end DiscriminantCuts

open DiscriminantCuts in
/-- **The discriminant graphs and negative Pell equations for 1105 and 5945.**
Use vertices 5, 13, 17 for 1105 and 5, 29, 41 for 5945. Join two distinct primes when either is
a quadratic nonresidue at the other. In the first graph 5 is joined to both other vertices, with
no other edge. Only constant colourings have even crossing degree at every vertex. In the
second graph the sole edge joins 29 and 41, so the only nontrivial even cut separates 5 from
both. The negative Pell equation x²−dy²=−1 has the solution (28488,857) for d=1105 but no
integer solution for d=5945.

Source: Franz Lemmermeyer, *Higher Descent on Pell Conics I*, [§5, pp. 10–11](https://arxiv.org/pdf/math/0311309#page=11).
Insolubility in the second example is proved independently by reduction with a norm-one unit. -/
public theorem the_discriminant_graphs_and_negative_pell_equations_for_1105_and_5945 :
    (∏ i, primes false i)=1105 ∧ (∏ i, primes true i)=5945 ∧
    (∀ i j, edge false i j=true ↔ i≠j ∧ (i=0 ∨ j=0)) ∧
    (∀ i j, edge true i j=true ↔ (i=1 ∧ j=2) ∨ (i=2 ∧ j=1)) ∧
    (∀ s, evenCut false s ↔ s 0=s 1 ∧ s 1=s 2) ∧ (∀ s, evenCut true s ↔ s 1=s 2) ∧
    (28488:ℤ)^2-1105*857^2= -1 ∧ ¬∃ x y : ℤ, x^2-5945*y^2= -1 := by
  exact ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,
    by decide +kernel,by decide +kernel,by decide,noMinus⟩

end MetaMathlibExt
