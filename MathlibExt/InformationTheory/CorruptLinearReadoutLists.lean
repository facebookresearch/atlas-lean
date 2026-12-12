/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic

/-!
# Lists of scalar readouts with corrupted probes

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.3, pp. 133–134; §7.5, Definition 7.37, p. 243. Vadhan defines Hamming
list decoding and local correction. The fixed linear-probe list under adversarial substitutions is
proved here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.CorruptLinearReadoutLists
open Finset
variable {F I V : Type*} [Field F] [Fintype I] [DecidableEq F]
variable [AddCommGroup V] [Module F V]

/-- **Messages compatible outside discarded probes.** Keep messages whose linear
probe vector agrees with the received symbols at every index not in $D$. The symbols
inside $D$ are unconstrained; they need not actually be wrong.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.3, pp. 133–134; §7.5, Definition 7.37, p. 243. Vadhan defines agreement
with a received word. This fiber is for fixed linear probes and a specified discard mask. -/
def fiber (A : V →ₗ[F] (I → F)) (r : I → F) (D : Finset I) : Set V := {v | ∀ i ∉ D,A v i=r i}

/-- **Feasible discarded-coordinate sets.** For a finite set of linear probes, keep the
masks of at most the given size outside which at least one message matches the report.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.3, pp. 133–134; §7.5, Definition 7.37, p. 243. Vadhan considers bounded
Hamming errors. This family collects the feasible discard choices. -/
noncomputable def masks (A : V →ₗ[F] (I → F)) (r : I → F) (e : ℕ) : Finset (Finset I) := by
  classical
  exact univ.filter (fun D ↦ D.card≤e ∧ (fiber A r D).Nonempty)

/-- **A scalar fiber is either a point or the whole field.** Fix a linear probe
map and a scalar target over a field. For each feasible corruption mask choose one
compatible message. If every invisible perturbation vanishes under the target, only its
chosen value is possible; otherwise every field element is possible. The complete list
under a bound of $e$ substitutions is the union of these alternatives over masks of size
at most $e$. If each feasible mask of that size has a determined target, the list has
at most as many values as there are feasible masks, regardless of field size.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.1.1, Definitions 5.2–5.3, pp. 133–134; §7.5, Definition 7.37, p. 243. Vadhan defines Hamming
list decoding and local correction. The scalar target lists for fixed linear probes with
corruptions are proved here. -/
theorem classify (A : V →ₗ[F] (I → F)) (T : V →ₗ[F] F) (r : I → F) (e : ℕ) :
    let ok := fun D ↦ (fiber A r D).Nonempty
    let fixed := fun D ↦ ∀ v ∈ fiber A 0 D,T v=0
    let L := {y | ∃ v,T v=y ∧ #{i | A v i≠r i}≤e}
    (∀ D v,v ∈ fiber A r D → T '' (fiber A r D)=
      (@ite (Set F) (fixed D) (Classical.propDecidable _) {T v} Set.univ)) ∧
      L=⋃ D ∈ masks A r e,T '' (fiber A r D) ∧
      ((∀ D,D.card≤e → ok D → fixed D) →
        ∃ S : Finset F,(S : Set F)=L ∧ S.card≤(masks A r e).card) := by
  classical
  intro ok fixed L
  have image D v (hv : v ∈ fiber A r D) :
      T '' (fiber A r D)=if fixed D then {T v} else Set.univ := by
    by_cases f : fixed D
    · rw [ite_eq_left f]; ext y; constructor
      · rintro ⟨w,hw,rfl⟩; have delta : w-v ∈ fiber A 0 D := by
          intro i hi; simp [map_sub,hw i hi,hv i hi]
        have z := f _ delta; simpa [map_sub,sub_eq_zero] using z
      · rintro rfl; exact ⟨v,hv,rfl⟩
    · rw [ite_eq_right f]; apply Set.eq_univ_of_forall; intro y
      change ¬(∀ d ∈ fiber A 0 D,T d=0) at f; push Not at f; obtain ⟨d,hd,non⟩ := f
      let a := (y-T v)/(T d)
      refine ⟨v+a • d,?_,?_⟩
      · intro i hi; rw [map_add,map_smul]; simp [hv i hi,hd i hi]
      · rw [map_add,map_smul]; change T v+a*T d=y; dsimp [a]; field_simp; ring
  let M := masks A r e
  have mask (D : Finset I) : D ∈ M ↔ D.card≤e ∧ ok D := by simp [M,masks,ok]
  have all : L=⋃ D ∈ M,T '' (fiber A r D) := by
    ext y; simp only [Set.mem_iUnion]; constructor
    · rintro ⟨v,rfl,small⟩; let D := univ.filter (fun i ↦ A v i≠r i)
      have hv : v ∈ fiber A r D := by
        intro i hi; by_contra ne; exact hi (mem_filter.mpr ⟨mem_univ _,ne⟩)
      exact ⟨D,(mask D).mpr ⟨small,v,hv⟩,v,hv,rfl⟩
    · rintro ⟨D,mem,v,hv,rfl⟩; refine ⟨v,rfl,?_⟩
      apply le_trans (card_le_card (t := D) ?_) ((mask D).mp mem).1
      intro i hi; by_contra notin; exact (mem_filter.mp hi).2 (hv i notin)
  refine ⟨image,all,?_⟩; intro fixedAll
  let val := fun D : M ↦ T (Classical.choose ((mask D).mp D.property).2)
  refine ⟨univ.image val,?_,by simpa [M] using card_image_le (s := univ) (f := val)⟩
  ext y; rw [all]; simp only [mem_coe,mem_image,mem_univ,true_and,Set.mem_iUnion]; constructor
  · rintro ⟨D,rfl⟩; exact ⟨D,D.property,_,Classical.choose_spec ((mask D).mp D.property).2,rfl⟩
  · rintro ⟨D,hD,hy⟩; let s : M := ⟨D,hD⟩; refine ⟨s,?_⟩
    have h := image D _ (Classical.choose_spec ((mask D).mp hD).2)
    rw [ite_eq_left (fixedAll D ((mask D).mp hD).1 ((mask D).mp hD).2)] at h
    rw [h] at hy; exact hy.symm

end MathlibExt.InformationTheory.CorruptLinearReadoutLists
