/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Fourier.BooleanCubeInfluence
import Mathlib.Tactic

@[expose] public section

namespace BooleanCube
open Finset
open scoped BigOperators

/-- **Successive shifted noise filters can isolate an entire signed Walsh level.**
At an interior positive correlation $r$, each shift $j$ acts on scores by $T_r-r^j I$.
A list of shifts kills a score exactly when it contains the degree of every nonzero
coefficient. Applying the shifts $0,\ldots,n$ except $k$ gives the full degree-$k$ projection
multiplied by the nonzero product of the differences $r^k-r^j$ over these other levels.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Proposition 2.47, p. 55, states the level multipliers of cube noise. The
real-space sequence of shifted-noise filters, its exact annihilation criterion and
reconstruction of the full signed level table in finitely many steps are proved here rather than
attributed to the book. -/
theorem shifted_noise_level_isolation {n : ℕ} (r : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (f : BoolCube n → ℝ) (k : ℕ) (hk : k ≤ n) :
    let step := fun (j : ℕ) (g : BoolCube n → ℝ) x => boolNoiseOp r g x-r^j*g x
    let run := fun js : List ℕ => js.foldr step f
    let gain := fun (js : List ℕ) d => (js.map fun j => r^d-r^j).prod
    let others := ((Finset.range (n+1)).erase k).toList
    let level := fun x => ∑ S : Finset (Fin n) with S.card=k,boolFourierCoeff n f S*cubeChi n S x
    (∀ js S,boolFourierCoeff n (run js) S=gain js S.card*boolFourierCoeff n f S) ∧
      (∀ js,run js=0 ↔ ∀ S : Finset (Fin n),boolFourierCoeff n f S≠0 → S.card∈js) ∧
      others.length=n ∧ gain others k≠0 ∧ (run others=fun x => gain others k*level x) ∧
      ∀ js,run js=0 → (∀ d<k,∃ S : Finset (Fin n),S.card=d ∧ boolFourierCoeff n f S≠0) →
        k≤js.length := by
  classical
  intro step run gain others level
  have spec js S : boolFourierCoeff n (run js) S=gain js S.card*boolFourierCoeff n f S := by
    induction js with
    | nil => simp [run,gain]
    | cons j js ih =>
      change boolFourierCoeff n (step j (run js)) S=_; dsimp only [step]
      rw [boolFourierCoeff_sub,boolFourierCoeff_const_mul,boolFourierCoeff_boolNoiseOp,ih]
      simp only [gain,List.map_cons,List.prod_cons]; ring
  have anti : StrictAnti (fun j : ℕ => r^j) := pow_right_strictAnti₀ hr.1 hr.2
  have zero js d : gain js d=0 ↔ d∈js := by
    dsimp only [gain]; rw [List.prod_eq_zero_iff,List.mem_map]; constructor
    · rintro ⟨j,hj,eq⟩; exact (anti.injective (sub_eq_zero.mp eq)) ▸ hj
    · intro h; exact ⟨d,h,sub_self _⟩
  have kills js : run js=0 ↔ ∀ S : Finset (Fin n),boolFourierCoeff n f S≠0 → S.card∈js := by
    constructor
    · intro h S nz; have v := spec js S; rw [h] at v
      change boolFourierCoeff n (fun _ => 0) S=_ at v
      simp only [boolFourierCoeff_const,ite_self] at v
      exact (zero js _).mp ((mul_eq_zero.mp v.symm).resolve_right nz)
    · intro h; apply boolFourierCoeff_injective; funext S; rw [spec]
      change _=boolFourierCoeff n (fun _ => 0) S
      simp only [boolFourierCoeff_const,ite_self]; by_cases nz : boolFourierCoeff n f S=0
      · rw [nz,mul_zero]
      · rw [(zero js _).mpr (h S nz),zero_mul]
  have notk : k∉others := by simp [others]
  have pick d (hd : d≤n) (ne : d≠k) : gain others d=0 :=
    (zero others d).mpr (by simp [others,ne,hd])
  have len : others.length=n := by
    simp [others,card_erase_of_mem (mem_range.mpr (Nat.lt_succ_of_le hk))]
  refine ⟨spec,kills,len,(fun z => notk ((zero others k).mp z)),?_,?_⟩
  · funext x; rw [←sum_boolFourierCoeff_mul_cubeChi (run others) x]; simp_rw [spec]
    dsimp only [level]; rw [sum_filter,mul_sum]; apply sum_congr rfl; intro S _
    by_cases e : S.card=k
    · simp [e,mul_assoc]
    · rw [pick S.card (by simpa using S.card_le_univ) e,ite_eq_right e,zero_mul,zero_mul,mul_zero]
  · intro js h supported
    have sub : Finset.range k ⊆ js.toFinset := by
      intro d hd; obtain ⟨S,card,nz⟩ := supported d (mem_range.mp hd); rw [←card]
      exact List.mem_toFinset.mpr ((kills js).mp h S nz)
    have le := card_le_card sub; simpa using le.trans js.toFinset_card_le

end BooleanCube
