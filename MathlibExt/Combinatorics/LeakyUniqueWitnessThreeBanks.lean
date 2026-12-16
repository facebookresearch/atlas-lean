/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-!
# Recovering optional third neighbors from leaky singleton tests

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan defines a unique neighbor by a single incident edge from an
activated set. The leaking two-hit readout and inverse for banked neighborhoods are derived here.
-/

@[expose] public section
namespace MathlibExt.Combinatorics.LeakyUniqueWitnessThreeBanks
open Finset

/-- **Local activation score for a banked singleton detector with double-hit leakage.**
In a named triple of test sites the three bits $x,y,z$ indicate activation. The
five nuisance masses $v_0,\ldots,v_4$ are the three single incidences and the
$AC,BC$ pair incidences. $m$ is the $AB$ pair incidence, including triples; $t$
is the triple mass. This multilinear expansion pays $0,1,c,0$ on an address
with zero, one, two or three active neighbors. It remains valid for an address
with no third neighbor. Only bits zero and one are queried.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan defines unique neighbors for activated left vertices. The
leaking local response and banked incidence model are defined here. -/
def readout (c m t : ℝ) (v : Fin 5 → ℝ) (x y z : ℝ) :=
  v 0*x+v 1*y+v 2*z+(c-2)*(m*x*y+v 3*x*z+v 4*y*z)+(3-3*c)*t*x*y*z

private def mixed (f : ℝ → ℝ → ℝ → ℝ) (z : ℝ) := f 1 1 z-f 0 1 z-f 1 0 z+f 0 0 z

private theorem contrast (c m t : ℝ) (v : Fin 5 → ℝ) (z : ℝ) :
    mixed (readout c m t v) z=(c-2)*m+(3-3*c)*t*z := by dsimp [mixed,readout]; ring

/-- **Below saturation two mixed scans and a pooled control recover the neighborhood law.**
Bank $C$ is finite and nonempty. Every address has one neighbor in banks $A,B$ and at most one
in bank $C$. Normalize the total address mass to one. Activating all of $A,B$ and none of $C$
thus reads $c$. Next form the $AB$ interaction at each named triple with its third site off and
on. With $c<1$, the pooled and mixed readings agree exactly when the leakage, the pure-pair
masses and the triple masses all agree, regardless of the nuisance terms. At $c=1$ a
four-address swap exchanges which pairs carry a third neighbor yet gives the same total on every
activation of all five sites involved.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.10(1), p. 126. Vadhan studies neighbors having exactly one active incidence. The
two- and three-bank mass inverse plus the mixed-degree saturation trade are derived here. -/
theorem recover {I J K : Type*} [Fintype K] [Nonempty K] (c C : ℝ) (below : c < 1)
    (p P : I → J → ℝ) (t T : I → J → K → ℝ) (v V : I → J → K → Fin 5 → ℝ) :
    let probe := fun g (a : I → J → ℝ) (b : I → J → K → ℝ) w i j k z ↦
      let f := readout g (a i j+∑ l,b i j l) (b i j k) (w i j k)
      f 1 1 z-f 0 1 z-f 1 0 z+f 0 0 z
    ((c=C ∧ ∀ i j k,probe c p t v i j k 0=probe C P T V i j k 0 ∧
        probe c p t v i j k 1=probe C P T V i j k 1) ↔ c=C ∧ p=P ∧ t=T) ∧
      (let score := fun a b d : ℝ ↦ a+b+d-(a*b+a*d+b*d)
       ∀ a b x y z : Bool,let bit := fun h : Bool ↦ if h then (1:ℝ) else 0
         score (bit a) (bit x) (bit z)+score (bit b) (bit y) (bit z)+
           score (bit a) (bit y) 0+score (bit b) (bit x) 0=
         score (bit a) (bit y) (bit z)+score (bit b) (bit x) (bit z)+
           score (bit a) (bit x) 0+score (bit b) (bit y) 0) := by
  intro probe; constructor
  · constructor
    · rintro ⟨rfl,obs⟩
      have data i j k := obs i j k
      change ∀ i j k,mixed _ 0=mixed _ 0 ∧ mixed _ 1=mixed _ 1 at data
      simp only [contrast,mul_zero,add_zero,mul_one] at data
      have tri : t=T := by
        funext i j k; apply mul_left_cancel₀ (by linarith only [below] : 3-3*c≠0)
        linear_combination (data i j k).2-(data i j k).1
      subst T; refine ⟨rfl,?_,rfl⟩; funext i j
      have m := mul_left_cancel₀ (by linarith only [below] : c-2≠0)
        (data i j (Classical.choice ‹Nonempty K›)).1
      exact add_right_cancel m
    · rintro ⟨rfl,rfl,rfl⟩; refine ⟨rfl,?_⟩; intro i j k
      change mixed _ 0=mixed _ 0 ∧ mixed _ 1=mixed _ 1; simp only [contrast,and_self]
  · intro score a b x y z bit; dsimp only [score]; ring

end MathlibExt.Combinatorics.LeakyUniqueWitnessThreeBanks
