/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ChainComplex.IntegralBlocks.Legs
import Mathlib.Tactic

/-!
# A coproduct of boundary-to-cycle blocks
-/

public noncomputable section
open CategoryTheory CategoryTheory.Limits HomologicalComplex Preadditive
namespace ChainComplex.AdjacentBlocks
variable {C : Type*} [Category* C] [Abelian C] (K : ChainComplex C ℕ)
variable (s : ∀ n : ℕ, (cyclesImageSequence K (n + 1) n).Splitting)

private abbrev parts (k : ℕ) := Cofan.mk (K.X k) fun n => (leg K s n).f k

private def bottom : IsColimit (parts K s 0) := by
  let e := lower K 0 ≪≫ asIso (K.iCycles 0)
  have h : (leg K s 0).f 0 = e.hom := leg_lower ..
  refine Cofan.IsColimit.mk (parts K s 0) (fun t => e.inv ≫ t.inj 0) ?_ ?_
  · intro t j; change (leg K s j).f 0 ≫ _ = _; cases j with
    | zero => rw [h, e.hom_inv_id_assoc]
    | succ j => exact (away K _ _ (by omega) (by omega)).eq_of_src ..
  · intro t f hf; have h₀ := hf 0
    change (leg K s 0).f 0 ≫ f = _ at h₀
    rw [← h₀, h, e.inv_hom_id_assoc]

private def positive (i : ℕ) : IsColimit (parts K s (i + 1)) := by
  let S := cyclesImageSequence K (i + 1) i
  let z := lower K (i + 1)
  let b := upper K i
  let l := K.iCycles (i + 1)
  let u : incoming K i ⟶ K.X (i + 1) := (s i).s
  let r : K.X (i + 1) ⟶ K.cycles (i + 1) := (s i).r
  let g := Abelian.factorThruImage (K.d (i + 1) i)
  have hz : (leg K s (i + 1)).f (i + 1) = z.hom ≫ l := leg_lower ..
  have hb : (leg K s i).f (i + 1) = b.hom ≫ u := leg_upper ..
  have lr : l ≫ r = 𝟙 _ := (s i).f_r
  have lg : l ≫ g = 0 := S.zero
  have ur : u ≫ r = 0 := (s i).s_r
  have ug : u ≫ g = 𝟙 _ := (s i).s_g
  have id : r ≫ l + g ≫ u = 𝟙 _ := (s i).id
  refine Cofan.IsColimit.mk (parts K s (i + 1))
    (fun t => (r ≫ z.inv ≫ t.inj (i + 1)) + (g ≫ b.inv ≫ t.inj i)) ?_ ?_
  · intro t j
    change (leg K s j).f (i + 1) ≫ _ = _
    by_cases hj : j = i + 1
    · subst j; rw [hz]; simp only [Category.assoc, comp_add, reassoc_of% lr, reassoc_of% lg,
        zero_comp, comp_zero, add_zero, z.hom_inv_id_assoc]
    by_cases hj' : j = i
    · subst j; rw [hb]; simp only [Category.assoc, comp_add, reassoc_of% ur, reassoc_of% ug,
        zero_comp, comp_zero, zero_add, b.hom_inv_id_assoc]
    exact (away K _ _ (by omega) (by omega)).eq_of_src ..
  · intro t f hf
    have a := hf (i + 1); have c := hf i
    change (leg K s (i + 1)).f (i + 1) ≫ f = _ at a
    change (leg K s i).f (i + 1) ≫ f = _ at c
    rw [← a, ← c, hz, hb]; simp only [Category.assoc, z.inv_hom_id_assoc, b.inv_hom_id_assoc]
    rw [← Category.assoc r l f, ← Category.assoc g u f, ← add_comp, id, Category.id_comp]

/-- **Splittings of the cycles–term–image sequences assemble adjacent two-term blocks.**
Let $C$ be a nonnegatively graded chain complex in an abelian category, with cycles $Z_n$
and boundaries $B_n$ in degree $n$. Choose a splitting of each sequence
$0\to Z_{n+1}\to C_{n+1}\to B_n\to0$. Then $C$ is the coproduct of the complexes
$B_n\hookrightarrow Z_n$ in degrees $n+1,n$, via the chosen sections and the cycles inclusions.
At degree $i>0$ the two contributions are $Z_i$ and $B_{i-1}$; at degree zero only $Z_0$
contributes.

Source: Posed as an exercise in Allen Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), author's online edition,
§2.2, Exercise 43(a), printed p. 159, for free abelian terms. The colimit formulation for
chosen splittings in an abelian category is derived here. -/
def isCoproduct : IsColimit (Cofan.mk K (leg K s)) := by
  apply isColimitOfEval; intro i
  refine (isColimitMapCoconeCofanMkEquiv (eval C _ i) (block K) (leg K s)).symm ?_
  cases i with
  | zero => exact bottom K s
  | succ i => exact positive K s i

end ChainComplex.AdjacentBlocks
