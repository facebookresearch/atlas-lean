/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Named leaf probes for competing levels of conditional-mean defects

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional prefix means, pp. 59–60. Vadhan resolves conditional expectations along prefixes
of fair bits. The competing-depth defect model and optimal leaf audit are derived here.
-/

@[expose] public section
namespace MathlibExt.Probability.CompetingPrefixDepthAudit
open Finset

/-- **Indistinguishable shallow and deep prefix-mean faults on the inspected leaves.**
A deep block $j$ descends from one coarse fork $p_j$. Its coarse displacement is
$s_j a_{p_j}$, where $s_j$ gives its shore, while its fine displacement is $b_j$
on one child and $-b_j$ on the other. Inspect one named leaf per selected child:
inside a child the competing effects are constant. The condition says that whenever
the two possible fault records agree at the probes, both effects vanish everywhere.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional prefix means, pp. 59–60. Vadhan describes conditional means at prefixes of a
fair binary choice. This two-depth signed displacement audit is defined here. -/
def resolves {I J : Type*} (p : J → I) (s : J → ℝ) (L R : Finset J) :=
  ∀ (a : I → ℝ) (b : J → ℝ),(∀ j∈L,s j*a (p j)=b j) → (∀ j∈R,s j*a (p j)= -b j) →
    (∀ i,a i=0) ∧ ∀ j,b j=0

/-- **A minimum two-depth audit needs one deep probe plus one duplicate shore per coarse fork.**
Assume each coarse fork has a deep descendant and its shore multiplier is nonzero
at every deep block. Resolution is equivalent to covering all deep blocks, with
at least one block probed on both sides for each distinct parent. A minimum layout
exists with exactly $|J|+|I|$ leaves. No balance of the numbers of descendants
under different parents is required. Failure of either coverage condition gives
explicit matching fault records.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§3.4, conditional prefix means, pp. 59–60. Vadhan's prefix averaging rule regards child changes
as opposite displacements. The competing-depth observation theorem and sharp common leaf budget
are derived here. -/
theorem minimum {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : J → I) (onto : Function.Surjective p) (s : J → ℝ) (nz : ∀ j, s j ≠ 0) :
    (∀ L R,resolves p s L R ↔ L∪R=univ ∧ (L∩R).image p=univ) ∧
      IsLeast {k | ∃ L R,resolves p s L R ∧ k=L.card+R.card} (Fintype.card J+Fintype.card I) := by
  classical
  have eqv (L R : Finset J) : resolves p s L R ↔ L∪R=univ ∧ (L∩R).image p=univ := by
    constructor
    · intro good; constructor
      · apply eq_univ_of_forall; intro j; by_contra no
        have e := good (fun _ ↦ 0) (fun i ↦ if i=j then 1 else 0)
          (by intro i hi; have n : i≠j := fun h ↦ no (h ▸ mem_union_left R hi); simp [n])
          (by intro i hi; have n : i≠j := fun h ↦ no (h ▸ mem_union_right L hi); simp [n])
        have z := e.2 j; norm_num at z
      · apply eq_univ_of_forall; intro i; by_contra no
        let a := fun k : I ↦ if k=i then (1:ℝ) else 0
        let b := fun j ↦ if j∈L then s j*a (p j) else -(s j*a (p j))
        have e := good a b (by intro j hj; simp [b,hj]) (by
          intro j hj; by_cases l : j∈L
          · have n : p j≠i := fun h ↦ no (mem_image.mpr ⟨j,mem_inter.mpr ⟨l,hj⟩,h⟩)
            simp [b,l,a,n]
          · simp [b,l])
        have z := e.1 i; norm_num [a] at z
    · rintro ⟨cover,dbl⟩ a b left right
      have zero i : a i=0 := by
        have mem : i∈(L∩R).image p := dbl ▸ mem_univ i
        obtain ⟨j,hj,rfl⟩ := mem_image.mp mem; obtain ⟨l,r⟩ := mem_inter.mp hj
        have z : s j*a (p j)=0 := by linarith only [left j l,right j r]
        exact (mul_eq_zero.mp z).resolve_left (nz j)
      refine ⟨zero,?_⟩; intro j; have all : j∈L∪R := cover ▸ mem_univ j
      rcases mem_union.mp all with l|r
      · rw [←left j l,zero,mul_zero]
      · have z := right j r; rw [zero,mul_zero] at z; linarith only [z]
  refine ⟨eqv,?_,?_⟩
  · choose g hg using onto; let R := (univ : Finset I).image g
    have inj : Function.Injective g := fun a b e ↦ (hg a).symm.trans ((congrArg p e).trans (hg b))
    refine ⟨univ,R,(eqv _ _).mpr ⟨by simp,?_⟩,?_⟩
    · rw [univ_inter]; apply eq_univ_of_forall; intro i
      exact mem_image.mpr ⟨g i,mem_image_of_mem _ (mem_univ _),hg i⟩
    · simp [R,card_image_of_injective _ inj]
  · rintro _ ⟨L,R,h,rfl⟩; obtain ⟨c,d⟩ := (eqv L R).mp h
    have z := card_union_add_card_inter L R; have b := card_image_le (s:=L∩R) (f:=p)
    rw [c,card_univ] at z; rw [d,card_univ] at b; omega

end MathlibExt.Probability.CompetingPrefixDepthAudit
