/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Automata.Register.VectorSpaceDeterminization
public import CSLibExt.Foundations.Nominal.WreathModularClosure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-!
# Vector Spaces over Finite Fields as Modular Closure Systems

`VectorSpaceDeterminization` treats `(𝔽₂^(ℕ), +, 0)`. This module generalizes it to the
countably infinite-dimensional vector space `VecFq K = ℕ →₀ K` over an arbitrary finite field
`K`, presented relationally by the finite signature `VecFqSig K` (a unary zero predicate, binary
graphs of `v ↦ c • v` for each `c : K`, and the ternary graph of addition).

## Main definitions and results

* `VecFq.spanFq`: computable `K`-span of a finite set of vectors (`|spanFq S| ≤ |K| ^ |S|`).
* `VecFq.aut_add`, `VecFq.aut_smulFq`: automorphisms of `vecFqStructure K` are `K`-linear.
* `VecFq.exists_relAut_extending`: every injective `K`-linear map on a finite subspace extends to an
  automorphism, via explicit invertible transvections `v ↦ v + ψ(v) • d` (`ψ d = 0`).
* `VecFq.modClosureSystem`: the non-distributive `ModClosureSystem` on `VecFq K` with
  `cl = spanFq`, `clBound n = |K| ^ n` and `univBound N = |K| ^ N`.
* `hasAtMostOrbits_nerodeClass_of_modClosureSystem`: for any relational structure whose
  automorphisms are reached by a group carrying a `ModClosureSystem` into which the atoms embed
  equivariantly, complementary NRAs have an orbit-finite Myhill–Nerode quotient.
* `orbitFinite_nerodeClass_of_nra_and_coNra_vecFq`, `exists_orbitFiniteDA_of_nra_and_coNra_vecFq`:
  `NRA ∩ co-NRA` collapses to orbit-finite deterministic automata over `(𝔽_q^(ℕ), +, 0)`.
* `orbitFinite_nerodeClass_of_nra_and_coNra_grassmannianEq`,
  `exists_orbitFiniteDA_of_nra_and_coNra_grassmannianEq`: the same for the fibered vector space
  `A₁ × 𝔽₂^(ℕ)` with base equivalence, fiberwise zero and fiberwise addition, through the wreath
  product `ModClosureSystem.wreath`.
-/

@[expose] public section

namespace Cslib.Automata.Register

open Cslib.Nominal Cslib.Language
open scoped Pointwise

universe u

/-- The countably infinite-dimensional vector space `K^(ℕ)` over a field `K`. -/
abbrev VecFq (K : Type u) [Zero K] : Type u := ℕ →₀ K

/-- Relational signature of a `K`-vector space: a unary zero predicate, the binary graph of
scalar multiplication by each `c : K`, and the ternary graph of addition. -/
inductive VecFqSig (K : Type u) : ℕ → Type u
  | zero : VecFqSig K 1
  | smul : K → VecFqSig K 2
  | add : VecFqSig K 3

namespace VecFq

variable {K : Type u} [Field K]

/-- Coordinatewise scalar multiplication on `VecFq K`. -/
noncomputable def smulFq (c : K) (v : VecFq K) : VecFq K :=
  Finsupp.mapRange (fun x => c * x) (mul_zero c) v

@[simp]
theorem smulFq_apply (c : K) (v : VecFq K) (n : ℕ) : smulFq c v n = c * v n :=
  Finsupp.mapRange_apply

theorem smulFq_add (c : K) (u v : VecFq K) : smulFq c (u + v) = smulFq c u + smulFq c v :=
  Finsupp.ext fun n => by simp only [smulFq_apply, Finsupp.add_apply]; ring

theorem add_smulFq (c d : K) (v : VecFq K) : smulFq (c + d) v = smulFq c v + smulFq d v :=
  Finsupp.ext fun n => by simp only [smulFq_apply, Finsupp.add_apply]; ring

theorem smulFq_smulFq (c d : K) (v : VecFq K) : smulFq c (smulFq d v) = smulFq (c * d) v :=
  Finsupp.ext fun n => by simp only [smulFq_apply]; ring

@[simp]
theorem one_smulFq (v : VecFq K) : smulFq 1 v = v :=
  Finsupp.ext fun n => by simp only [smulFq_apply, one_mul]

@[simp]
theorem zero_smulFq (v : VecFq K) : smulFq 0 v = 0 :=
  Finsupp.ext fun n => by simp only [smulFq_apply, zero_mul, Finsupp.coe_zero, Pi.zero_apply]

@[simp]
theorem smulFq_zero (c : K) : smulFq c (0 : VecFq K) = 0 :=
  Finsupp.ext fun n => by simp only [smulFq_apply, mul_zero, Finsupp.coe_zero, Pi.zero_apply]

theorem neg_one_smulFq (v : VecFq K) : smulFq (-1) v = -v :=
  Finsupp.ext fun n => by simp only [smulFq_apply, Finsupp.coe_neg, Pi.neg_apply]; ring

theorem sum_apply_fq {ι : Type*} (s : Finset ι) (f : ι → VecFq K) (n : ℕ) :
    (∑ i ∈ s, f i) n = ∑ i ∈ s, f i n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Finsupp.add_apply, ih]

theorem smulFq_sum {ι : Type*} (c : K) (s : Finset ι) (f : ι → VecFq K) :
    smulFq c (∑ i ∈ s, f i) = ∑ i ∈ s, smulFq c (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, smulFq_add, ih]

/-- Standard basis vector `e_k`. -/
noncomputable def stdFq (k : ℕ) : VecFq K := Finsupp.single k 1

theorem stdFq_self (k : ℕ) : (stdFq k : VecFq K) k = 1 := Finsupp.single_eq_same

theorem stdFq_ne {k j : ℕ} (h : j ≠ k) : (stdFq k : VecFq K) j = 0 := Finsupp.single_eq_of_ne h

end VecFq

/-- The infinite-dimensional `K`-vector space `(K^(ℕ), +, (c • ·)_{c ∈ K}, 0)` as a
`RelStructure`. -/
def vecFqStructure (K : Type u) [Field K] : RelStructure (VecFqSig K) (VecFq K) where
  interp
    | .zero, v => v 0 = 0
    | .smul c, v => v 1 = VecFq.smulFq c (v 0)
    | .add, v => v 0 + v 1 = v 2

/-- Over a finite field the signature `VecFqSig K` is a finite relational vocabulary. -/
instance instFiniteVecFqSig (K : Type u) [Finite K] : Finite (Σ k, VecFqSig K k) := by
  refine Finite.of_surjective (fun x : Option (Option K) => match x with
    | none => (⟨1, .zero⟩ : Σ k, VecFqSig K k)
    | some none => ⟨3, .add⟩
    | some (some c) => ⟨2, .smul c⟩) ?_
  rintro ⟨k, R⟩
  cases R with
  | zero => exact ⟨none, rfl⟩
  | smul c => exact ⟨some (some c), rfl⟩
  | add => exact ⟨some none, rfl⟩

/-- Automorphism group `Aut(K^(ℕ), +, (c • ·), 0)`. -/
abbrev VecFqAut (K : Type u) [Field K] : Type u := RelAut (vecFqStructure K)

namespace VecFq

variable {K : Type u} [Field K]

theorem aut_zero (g : VecFqAut K) : g • (0 : VecFq K) = 0 :=
  (g.map_rel_iff .zero fun _ => 0).mpr rfl

theorem aut_add (g : VecFqAut K) (u v : VecFq K) : g • (u + v) = g • u + g • v := by
  let tup : Fin 3 → VecFq K := ![u, v, u + v]
  have h : (vecFqStructure K).interp .add tup := rfl
  exact ((g.map_rel_iff .add tup).mpr h).symm

theorem aut_smulFq (g : VecFqAut K) (c : K) (v : VecFq K) :
    g • smulFq c v = smulFq c (g • v) := by
  let tup : Fin 2 → VecFq K := ![v, smulFq c v]
  have h : (vecFqStructure K).interp (.smul c) tup := rfl
  exact (g.map_rel_iff (.smul c) tup).mpr h

theorem aut_sum {ι : Type*} (g : VecFqAut K) (s : Finset ι) (f : ι → VecFq K) :
    g • (∑ i ∈ s, f i) = ∑ i ∈ s, g • f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using aut_zero g
  | insert a t ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, aut_add, ih]

theorem aut_sub (g : VecFqAut K) (u v : VecFq K) : g • (u - v) = g • u - g • v := by
  have h := aut_add g (u - v) v
  rw [sub_add_cancel] at h
  rw [h, add_sub_cancel_right]

/-! ### Finite subspaces and spans -/

/-- A finite set of vectors is a `K`-subspace. -/
def IsSubspaceFq (W : Finset (VecFq K)) : Prop :=
  (0 : VecFq K) ∈ W ∧ (∀ u ∈ W, ∀ v ∈ W, u + v ∈ W) ∧ ∀ (c : K), ∀ u ∈ W, smulFq c u ∈ W

theorem IsSubspaceFq.sum_mem {ι : Type*} {W : Finset (VecFq K)} (hW : IsSubspaceFq W)
    (s : Finset ι) (f : ι → VecFq K) (hf : ∀ i ∈ s, f i ∈ W) : (∑ i ∈ s, f i) ∈ W := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hW.1
  | insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact hW.2.1 _ (hf a (Finset.mem_insert_self a t)) _
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem IsSubspaceFq.lincomb_mem {W T : Finset (VecFq K)} (hW : IsSubspaceFq W) (hT : T ⊆ W)
    (c : VecFq K → K) : (∑ v ∈ T, smulFq (c v) v) ∈ W :=
  hW.sum_mem T _ fun v hv => hW.2.2 (c v) v (hT hv)

theorem IsSubspaceFq.neg_mem {W : Finset (VecFq K)} (hW : IsSubspaceFq W) {u : VecFq K}
    (hu : u ∈ W) : -u ∈ W := by
  rw [← neg_one_smulFq]
  exact hW.2.2 _ u hu

theorem IsSubspaceFq.sub_mem {W : Finset (VecFq K)} (hW : IsSubspaceFq W) {u v : VecFq K}
    (hu : u ∈ W) (hv : v ∈ W) : u - v ∈ W := by
  rw [sub_eq_add_neg]
  exact hW.2.1 u hu _ (hW.neg_mem hv)

theorem isSubspaceFq_zero : IsSubspaceFq ({0} : Finset (VecFq K)) :=
  ⟨Finset.mem_singleton_self 0,
    fun u hu v hv => by
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv, add_zero]
      exact Finset.mem_singleton_self 0,
    fun c u hu => by
      rw [Finset.mem_singleton.mp hu, smulFq_zero]
      exact Finset.mem_singleton_self 0⟩

/-! ### Coordinates, fresh coordinates and invertible transvections -/

theorem exists_fresh_coord (T : Finset (VecFq K)) : ∃ k : ℕ, ∀ v ∈ T, v k = 0 := by
  refine ⟨(T.biUnion Finsupp.support).sup id + 1, fun v hv => ?_⟩
  by_contra hvk
  have hmem : (T.biUnion Finsupp.support).sup id + 1 ∈ T.biUnion Finsupp.support :=
    Finset.mem_biUnion.mpr ⟨v, hv, Finsupp.mem_support_iff.mpr hvk⟩
  have hle : (T.biUnion Finsupp.support).sup id + 1 ≤ (T.biUnion Finsupp.support).sup id :=
    Finset.le_sup (f := id) hmem
  omega

/-- Build an automorphism of `vecFqStructure K` from an invertible additive, `K`-homogeneous map.
-/
noncomputable def relAutOfLinear (f f' : VecFq K → VecFq K) (hf'f : ∀ v, f' (f v) = v)
    (hff' : ∀ v, f (f' v) = v) (hadd : ∀ u v, f (u + v) = f u + f v)
    (hsmul : ∀ (c : K) v, f (smulFq c v) = smulFq c (f v)) : VecFqAut K where
  toEquiv := ⟨f, f', hf'f, hff'⟩
  map_rel_iff' := fun {_} R tup => by
    have hinj : Function.Injective f := fun a b h => by rw [← hf'f a, h, hf'f b]
    have hf0 : f 0 = 0 := by
      have h := hsmul 0 0
      rwa [zero_smulFq, zero_smulFq] at h
    cases R with
    | zero =>
      change f (tup 0) = 0 ↔ tup 0 = 0
      exact ⟨fun h => hinj (h.trans hf0.symm), fun h => by rw [h, hf0]⟩
    | smul c =>
      change f (tup 1) = smulFq c (f (tup 0)) ↔ tup 1 = smulFq c (tup 0)
      rw [← hsmul]
      exact hinj.eq_iff
    | add =>
      change f (tup 0) + f (tup 1) = f (tup 2) ↔ tup 0 + tup 1 = tup 2
      rw [← hadd]
      exact hinj.eq_iff

@[simp]
theorem relAutOfLinear_apply (f f' : VecFq K → VecFq K) (hf'f : ∀ v, f' (f v) = v)
    (hff' : ∀ v, f (f' v) = v) (hadd : ∀ u v, f (u + v) = f u + f v)
    (hsmul : ∀ (c : K) v, f (smulFq c v) = smulFq c (f v)) (v : VecFq K) :
    relAutOfLinear f f' hf'f hff' hadd hsmul • v = f v := rfl

/-- The invertible transvection `v ↦ v + ψ(v) • d` for a linear functional `ψ` with `ψ d = 0`;
its inverse is `v ↦ v - ψ(v) • d`. -/
noncomputable def transvectionFq (ψ : VecFq K → K) (hψadd : ∀ u v, ψ (u + v) = ψ u + ψ v)
    (hψsmul : ∀ (c : K) v, ψ (smulFq c v) = c * ψ v) (d : VecFq K) (hψd : ψ d = 0) :
    VecFqAut K :=
  have hψf : ∀ (a : K) (v : VecFq K), ψ (v + smulFq a d) = ψ v := fun a v => by
    rw [hψadd, hψsmul, hψd, mul_zero, add_zero]
  relAutOfLinear (fun v => v + smulFq (ψ v) d) (fun v => v + smulFq (-(ψ v)) d)
    (fun v => by
      rw [hψf, add_assoc, ← add_smulFq, add_neg_cancel, zero_smulFq, add_zero])
    (fun v => by
      rw [hψf, add_assoc, ← add_smulFq, neg_add_cancel, zero_smulFq, add_zero])
    (fun u v => by
      rw [hψadd, add_smulFq]
      abel)
    (fun c v => by
      rw [hψsmul, smulFq_add, smulFq_smulFq])

@[simp]
theorem transvectionFq_apply (ψ : VecFq K → K) (hψadd : ∀ u v, ψ (u + v) = ψ u + ψ v)
    (hψsmul : ∀ (c : K) v, ψ (smulFq c v) = c * ψ v) (d : VecFq K) (hψd : ψ d = 0)
    (v : VecFq K) : transvectionFq ψ hψadd hψsmul d hψd • v = v + smulFq (ψ v) d := rfl

section DecidableK

variable [DecidableEq K]

theorem IsSubspaceFq.image_smul {W : Finset (VecFq K)} (hW : IsSubspaceFq W) (g : VecFqAut K) :
    IsSubspaceFq (W.image (g • ·)) := by
  refine ⟨Finset.mem_image.mpr ⟨0, hW.1, aut_zero g⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_image.mpr ⟨u + v, hW.2.1 u hu v hv, aut_add g u v⟩
  · intro c x hx
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.mem_image.mpr ⟨smulFq c u, hW.2.2 c u hu, aut_smulFq g c u⟩

theorem IsSubspaceFq.inter {U W : Finset (VecFq K)} (hU : IsSubspaceFq U) (hW : IsSubspaceFq W) :
    IsSubspaceFq (U ∩ W) :=
  ⟨Finset.mem_inter.mpr ⟨hU.1, hW.1⟩,
    fun u hu v hv => Finset.mem_inter.mpr ⟨hU.2.1 u (Finset.mem_inter.mp hu).1 v
      (Finset.mem_inter.mp hv).1, hW.2.1 u (Finset.mem_inter.mp hu).2 v (Finset.mem_inter.mp hv).2⟩,
    fun c u hu => Finset.mem_inter.mpr ⟨hU.2.2 c u (Finset.mem_inter.mp hu).1,
      hW.2.2 c u (Finset.mem_inter.mp hu).2⟩⟩

/-! ### Separating functionals and moving vectors to fresh basis vectors -/

/-- Given a finite subspace `W` and `w ∉ W`, there is a `K`-linear functional vanishing on `W`,
equal to `1` at `w`, and vanishing on every vector that vanishes on the supports of `W ∪ {w}`. -/
private theorem exists_sep_functional_fq :
    ∀ (n : ℕ) {W : Finset (VecFq K)} (_ : IsSubspaceFq W)
      (_ : (W.biUnion Finsupp.support).card ≤ n) {w : VecFq K} (_ : w ∉ W),
      ∃ φ : VecFq K → K, (∀ x y, φ (x + y) = φ x + φ y) ∧
        (∀ (c : K) x, φ (smulFq c x) = c * φ x) ∧ (∀ u ∈ W, φ u = 0) ∧ φ w = 1 ∧
        (∀ x, (∀ j ∈ (W ∪ {w}).biUnion Finsupp.support, x j = 0) → φ x = 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro W hW hsupp_le w hw
    by_cases hW_zero : ∀ u ∈ W, u = 0
    · have hw_ne0 : w ≠ 0 := fun h0 => hw (h0 ▸ hW.1)
      obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.mpr hw_ne0
      have hwj : w j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
      refine ⟨fun x => (w j₀)⁻¹ * x j₀, fun x y => ?_, fun c x => ?_, fun u hu => ?_, ?_,
        fun x hx => ?_⟩
      · simp only [Finsupp.add_apply]; ring
      · simp only [smulFq_apply]; ring
      · simp only [hW_zero u hu, Finsupp.coe_zero, Pi.zero_apply, mul_zero]
      · exact inv_mul_cancel₀ hwj
      · simp only [hx j₀ (Finset.mem_biUnion.mpr ⟨w, by simp, hj₀⟩), mul_zero]
    · have hex_u₀ : ∃ u₀ ∈ W, u₀ ≠ 0 := by
        by_contra hall
        exact hW_zero fun u hu => Classical.not_not.mp fun hne => hall ⟨u, hu, hne⟩
      obtain ⟨u₀, hu₀W, hu₀_ne0⟩ := hex_u₀
      obtain ⟨j₀, hj₀⟩ := Finsupp.support_nonempty_iff.mpr hu₀_ne0
      have ha : u₀ j₀ ≠ 0 := Finsupp.mem_support_iff.mp hj₀
      let P : VecFq K → VecFq K := fun v => v + smulFq (-(v j₀ * (u₀ j₀)⁻¹)) u₀
      have hP_add : ∀ x y, P (x + y) = P x + P y := fun x y => by
        change (x + y) + smulFq (-((x + y) j₀ * (u₀ j₀)⁻¹)) u₀ =
          (x + smulFq (-(x j₀ * (u₀ j₀)⁻¹)) u₀) + (y + smulFq (-(y j₀ * (u₀ j₀)⁻¹)) u₀)
        rw [Finsupp.add_apply, show -((x j₀ + y j₀) * (u₀ j₀)⁻¹) =
          -(x j₀ * (u₀ j₀)⁻¹) + -(y j₀ * (u₀ j₀)⁻¹) by ring, add_smulFq]
        abel
      have hP_smul : ∀ (c : K) x, P (smulFq c x) = smulFq c (P x) := fun c x => by
        change smulFq c x + smulFq (-((smulFq c x) j₀ * (u₀ j₀)⁻¹)) u₀ =
          smulFq c (x + smulFq (-(x j₀ * (u₀ j₀)⁻¹)) u₀)
        rw [smulFq_apply, smulFq_add, smulFq_smulFq,
          show -(c * x j₀ * (u₀ j₀)⁻¹) = c * -(x j₀ * (u₀ j₀)⁻¹) by ring]
      have hP_j₀ : ∀ v, (P v) j₀ = 0 := fun v => by
        change (v + smulFq (-(v j₀ * (u₀ j₀)⁻¹)) u₀) j₀ = 0
        rw [Finsupp.add_apply, smulFq_apply, neg_mul, mul_assoc, inv_mul_cancel₀ ha, mul_one,
          add_neg_cancel]
      have hP_mem : ∀ v ∈ W, P v ∈ W := fun v hv => hW.2.1 v hv _ (hW.2.2 _ u₀ hu₀W)
      have hP_zero : P 0 = 0 := by
        have h := hP_smul 0 0
        rwa [zero_smulFq, zero_smulFq] at h
      let W' := W.image P
      have hW'_sub : W' ⊆ W := fun y hy => by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        exact hP_mem v hv
      have hW'_isSub : IsSubspaceFq W' := by
        refine ⟨Finset.mem_image.mpr ⟨0, hW.1, hP_zero⟩, ?_, ?_⟩
        · intro x hx y hy
          obtain ⟨v₁, hv₁, rfl⟩ := Finset.mem_image.mp hx
          obtain ⟨v₂, hv₂, rfl⟩ := Finset.mem_image.mp hy
          exact Finset.mem_image.mpr ⟨v₁ + v₂, hW.2.1 _ hv₁ _ hv₂, hP_add _ _⟩
        · intro c x hx
          obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
          exact Finset.mem_image.mpr ⟨smulFq c v, hW.2.2 c v hv, hP_smul c v⟩
      have hPw_not : P w ∉ W' := by
        intro hmem
        have hPwW : P w ∈ W := hW'_sub hmem
        have hrec : w = P w + smulFq (w j₀ * (u₀ j₀)⁻¹) u₀ := by
          change w = (w + smulFq (-(w j₀ * (u₀ j₀)⁻¹)) u₀) + smulFq (w j₀ * (u₀ j₀)⁻¹) u₀
          rw [add_assoc, ← add_smulFq, neg_add_cancel, zero_smulFq, add_zero]
        exact hw (hrec ▸ hW.2.1 _ hPwW _ (hW.2.2 _ u₀ hu₀W))
      have hsupp_P : ∀ v, (P v).support ⊆ v.support ∪ u₀.support := fun v k hk => by
        have hne := Finsupp.mem_support_iff.mp hk
        by_contra hnot
        simp only [Finset.mem_union, Finsupp.mem_support_iff, not_or, not_not] at hnot
        apply hne
        change (v + smulFq (-(v j₀ * (u₀ j₀)⁻¹)) u₀) k = 0
        rw [Finsupp.add_apply, smulFq_apply, hnot.1, hnot.2, mul_zero, add_zero]
      have hj₀_in : j₀ ∈ W.biUnion Finsupp.support := Finset.mem_biUnion.mpr ⟨u₀, hu₀W, hj₀⟩
      have hW'_supp : W'.biUnion Finsupp.support ⊆ (W.biUnion Finsupp.support).erase j₀ := by
        intro k hk
        obtain ⟨y, hy, hky⟩ := Finset.mem_biUnion.mp hk
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hy
        have hk_ne : k ≠ j₀ := fun hEq => (Finsupp.mem_support_iff.mp hky) (hEq ▸ hP_j₀ v)
        refine Finset.mem_erase.mpr ⟨hk_ne, ?_⟩
        rcases Finset.mem_union.mp (hsupp_P v hky) with hkv | hku₀
        · exact Finset.mem_biUnion.mpr ⟨v, hv, hkv⟩
        · exact Finset.mem_biUnion.mpr ⟨u₀, hu₀W, hku₀⟩
      have hcard_lt : (W'.biUnion Finsupp.support).card < n := by
        have hle := Finset.card_le_card hW'_supp
        rw [Finset.card_erase_of_mem hj₀_in] at hle
        have hpos : 1 ≤ (W.biUnion Finsupp.support).card := Finset.card_pos.mpr ⟨j₀, hj₀_in⟩
        omega
      obtain ⟨φ', hφ'_add, hφ'_smul, hφ'_W', hφ'_Pw, hφ'_van⟩ :=
        ih _ hcard_lt hW'_isSub le_rfl hPw_not
      refine ⟨fun x => φ' (P x), fun x y => by simp only [hP_add, hφ'_add],
        fun c x => by simp only [hP_smul, hφ'_smul],
        fun u hu => hφ'_W' (P u) (Finset.mem_image_of_mem P hu), hφ'_Pw, ?_⟩
      intro x hx
      have hxj₀ : x j₀ = 0 :=
        hx j₀ (Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_union_left _ hu₀W, hj₀⟩)
      have hPx : P x = x := by
        change x + smulFq (-(x j₀ * (u₀ j₀)⁻¹)) u₀ = x
        rw [hxj₀, zero_mul, neg_zero, zero_smulFq, add_zero]
      change φ' (P x) = 0
      rw [hPx]
      apply hφ'_van x
      intro k hk
      obtain ⟨y, hy, hky⟩ := Finset.mem_biUnion.mp hk
      rcases Finset.mem_union.mp hy with hyW' | hyPw
      · have hkW := Finset.erase_subset j₀ _
          (hW'_supp (Finset.mem_biUnion.mpr ⟨y, hyW', hky⟩))
        obtain ⟨v, hvW, hkv⟩ := Finset.mem_biUnion.mp hkW
        exact hx k (Finset.mem_biUnion.mpr ⟨v, Finset.mem_union_left _ hvW, hkv⟩)
      · rw [Finset.mem_singleton.mp hyPw] at hky
        rcases Finset.mem_union.mp (hsupp_P w hky) with hkw | hku₀
        · exact hx k (Finset.mem_biUnion.mpr ⟨w, by simp, hkw⟩)
        · exact hx k (Finset.mem_biUnion.mpr ⟨u₀, Finset.mem_union_left _ hu₀W, hku₀⟩)

omit [DecidableEq K] in
/-- Move a vector `w ∉ A₀` to the basis vector `e_k` of a coordinate `k` unused by `A₀ ∪ {w}`,
fixing `A₀` pointwise: `v ↦ v + φ(v) • e_k`, then `v ↦ v - v_k • w`. -/
theorem exists_aut_move_to_fresh {A₀ : Finset (VecFq K)} (hA₀ : IsSubspaceFq A₀)
    {w : VecFq K} (hw : w ∉ A₀) {k : ℕ} (hk_A₀ : ∀ u ∈ A₀, u k = 0) (hk_w : w k = 0) :
    ∃ τ : VecFqAut K, (∀ u ∈ A₀, τ • u = u) ∧ τ • w = stdFq k := by
  classical
  obtain ⟨φ, hφ_add, hφ_smul, hφ_A₀, hφ_w, hφ_van⟩ :=
    exists_sep_functional_fq (A₀.biUnion Finsupp.support).card hA₀ le_rfl hw
  have hφ_ek : φ (stdFq k) = 0 := by
    apply hφ_van
    intro j hj
    have hjk : j ≠ k := by
      intro hEq
      subst hEq
      obtain ⟨v, hv, hjv⟩ := Finset.mem_biUnion.mp hj
      have hvj : v j = 0 := by
        rcases Finset.mem_union.mp hv with hvA₀ | hvw
        · exact hk_A₀ v hvA₀
        · rw [Finset.mem_singleton.mp hvw]; exact hk_w
      exact (Finsupp.mem_support_iff.mp hjv) hvj
    exact stdFq_ne hjk
  let ψ : VecFq K → K := fun v => -(v k)
  have hψ_add : ∀ u v, ψ (u + v) = ψ u + ψ v := fun u v => by
    simp only [ψ, Finsupp.add_apply, neg_add]
  have hψ_smul : ∀ (c : K) v, ψ (smulFq c v) = c * ψ v := fun c v => by
    simp only [ψ, smulFq_apply, mul_neg]
  have hψ_w : ψ w = 0 := by simp only [ψ, hk_w, neg_zero]
  let τ₁ := transvectionFq φ hφ_add hφ_smul (stdFq k) hφ_ek
  let τ₂ := transvectionFq ψ hψ_add hψ_smul w hψ_w
  refine ⟨τ₂ * τ₁, fun u hu => ?_, ?_⟩
  · rw [mul_smul]
    have h1 : τ₁ • u = u := by
      change u + smulFq (φ u) (stdFq k) = u
      rw [hφ_A₀ u hu, zero_smulFq, add_zero]
    rw [h1]
    change u + smulFq (ψ u) w = u
    simp only [ψ, hk_A₀ u hu, neg_zero, zero_smulFq, add_zero]
  · rw [mul_smul]
    have h1 : τ₁ • w = w + stdFq k := by
      change w + smulFq (φ w) (stdFq k) = w + stdFq k
      rw [hφ_w, one_smulFq]
    rw [h1]
    change (w + stdFq k) + smulFq (ψ (w + stdFq k)) w = stdFq k
    have hval : ψ (w + stdFq k) = -1 := by
      simp only [ψ, Finsupp.add_apply, hk_w, stdFq_self, zero_add]
    rw [hval, neg_one_smulFq]
    abel

omit [DecidableEq K] in
/-- Any two vectors outside a finite subspace `D` are related by an automorphism fixing `D`
pointwise. -/
theorem exists_aut_fix_move {D : Finset (VecFq K)} (hD : IsSubspaceFq D) {x y : VecFq K}
    (hx : x ∉ D) (hy : y ∉ D) : ∃ σ : VecFqAut K, (∀ u ∈ D, σ • u = u) ∧ σ • x = y := by
  classical
  obtain ⟨k, hk⟩ := exists_fresh_coord (insert x (insert y D))
  obtain ⟨τx, hτx_fix, hτx⟩ := exists_aut_move_to_fresh hD hx
    (fun u hu => hk u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)))
    (hk x (Finset.mem_insert_self _ _))
  obtain ⟨τy, hτy_fix, hτy⟩ := exists_aut_move_to_fresh hD hy
    (fun u hu => hk u (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)))
    (hk y (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)))
  refine ⟨τy⁻¹ * τx, fun u hu => ?_, ?_⟩
  · rw [mul_smul, hτx_fix u hu, inv_smul_eq_iff, hτy_fix u hu]
  · rw [mul_smul, hτx, inv_smul_eq_iff, hτy]

end DecidableK

variable [Fintype K] [DecidableEq K]

/-- `K`-linear span of a finite set of vectors: the image of all coefficient functions. -/
noncomputable def spanFq (S : Finset (VecFq K)) : Finset (VecFq K) :=
  (Finset.univ : Finset (S → K)).image fun c => ∑ v : S, smulFq (c v) (v : VecFq K)

theorem mem_spanFq {S : Finset (VecFq K)} {x : VecFq K} :
    x ∈ spanFq S ↔ ∃ c : VecFq K → K, ∑ v ∈ S, smulFq (c v) v = x := by
  unfold spanFq
  rw [Finset.mem_image]
  constructor
  · rintro ⟨c, -, rfl⟩
    refine ⟨fun v => if h : v ∈ S then c ⟨v, h⟩ else 0, ?_⟩
    rw [← Finset.sum_coe_sort S]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [Finset.coe_mem, ↓reduceDIte]
  · rintro ⟨c, rfl⟩
    exact ⟨fun v => c v.1, Finset.mem_univ _, Finset.sum_coe_sort S fun v => smulFq (c v) v⟩

theorem card_spanFq_le (S : Finset (VecFq K)) :
    (spanFq S).card ≤ Fintype.card K ^ S.card := by
  unfold spanFq
  calc _ ≤ (Finset.univ : Finset (S → K)).card := Finset.card_image_le
    _ = Fintype.card K ^ S.card := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe]

theorem isSubspaceFq_spanFq (S : Finset (VecFq K)) : IsSubspaceFq (spanFq S) := by
  refine ⟨mem_spanFq.mpr ⟨fun _ => 0, by simp⟩, ?_, ?_⟩
  · intro x hx y hy
    obtain ⟨c₁, rfl⟩ := mem_spanFq.mp hx
    obtain ⟨c₂, rfl⟩ := mem_spanFq.mp hy
    refine mem_spanFq.mpr ⟨fun v => c₁ v + c₂ v, ?_⟩
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => add_smulFq _ _ _
  · intro c x hx
    obtain ⟨c₁, rfl⟩ := mem_spanFq.mp hx
    refine mem_spanFq.mpr ⟨fun v => c * c₁ v, ?_⟩
    rw [smulFq_sum]
    exact Finset.sum_congr rfl fun v _ => (smulFq_smulFq _ _ _).symm

theorem subset_spanFq (S : Finset (VecFq K)) : S ⊆ spanFq S := by
  intro v hv
  refine mem_spanFq.mpr ⟨fun w => if w = v then 1 else 0, ?_⟩
  rw [Finset.sum_eq_single v]
  · simp
  · intro b _ hbv
    simp [hbv]
  · intro hv'
    exact absurd hv hv'

theorem spanFq_subset_of {S W : Finset (VecFq K)} (hW : IsSubspaceFq W) (hSW : S ⊆ W) :
    spanFq S ⊆ W := by
  intro x hx
  obtain ⟨c, rfl⟩ := mem_spanFq.mp hx
  exact hW.lincomb_mem hSW c

theorem spanFq_mono {S T : Finset (VecFq K)} (hST : S ⊆ T) : spanFq S ⊆ spanFq T :=
  spanFq_subset_of (isSubspaceFq_spanFq T) (hST.trans (subset_spanFq T))

theorem spanFq_eq_self_iff {W : Finset (VecFq K)} : spanFq W = W ↔ IsSubspaceFq W :=
  ⟨fun h => h ▸ isSubspaceFq_spanFq W,
    fun hW => Finset.Subset.antisymm (spanFq_subset_of hW Finset.Subset.rfl) (subset_spanFq W)⟩

theorem spanFq_idem (S : Finset (VecFq K)) : spanFq (spanFq S) = spanFq S :=
  spanFq_eq_self_iff.mpr (isSubspaceFq_spanFq S)

theorem smul_eq_of_mem_spanFq {g : VecFqAut K} {S : Finset (VecFq K)} {v : VecFq K}
    (hfix : ∀ u ∈ S, g • u = u) (hv : v ∈ spanFq S) : g • v = v := by
  obtain ⟨c, rfl⟩ := mem_spanFq.mp hv
  rw [aut_sum]
  exact Finset.sum_congr rfl fun u hu => by rw [aut_smulFq, hfix u hu]

theorem spanFq_smul (g : VecFqAut K) (S : Finset (VecFq K)) :
    spanFq (S.image (g • ·)) = (spanFq S).image (g • ·) := by
  apply Finset.Subset.antisymm
  · exact spanFq_subset_of ((isSubspaceFq_spanFq S).image_smul g)
      (Finset.image_subset_image (subset_spanFq S))
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨c, rfl⟩ := mem_spanFq.mp hx
    rw [aut_sum]
    refine (isSubspaceFq_spanFq _).sum_mem S _ fun v hv => ?_
    rw [aut_smulFq]
    exact (isSubspaceFq_spanFq _).2.2 _ _
      (subset_spanFq _ (Finset.mem_image_of_mem _ hv))

/-- Sum decomposition: the span of two subspaces consists of the sums `c + h`. -/
theorem mem_spanFq_union_iff {C H : Finset (VecFq K)} (hC : IsSubspaceFq C) (hH : IsSubspaceFq H)
    {x : VecFq K} : x ∈ spanFq (C ∪ H) ↔ ∃ c ∈ C, ∃ h ∈ H, c + h = x := by
  constructor
  · intro hx
    let D : Finset (VecFq K) := (C ×ˢ H).image fun p => p.1 + p.2
    have hmemD : ∀ y, y ∈ D ↔ ∃ c ∈ C, ∃ h ∈ H, c + h = y := by
      intro y
      simp only [D, Finset.mem_image, Finset.mem_product]
      constructor
      · rintro ⟨⟨c, h⟩, ⟨hc, hh⟩, rfl⟩
        exact ⟨c, hc, h, hh, rfl⟩
      · rintro ⟨c, hc, h, hh, rfl⟩
        exact ⟨⟨c, h⟩, ⟨hc, hh⟩, rfl⟩
    have hD : IsSubspaceFq D := by
      refine ⟨(hmemD 0).mpr ⟨0, hC.1, 0, hH.1, add_zero 0⟩, ?_, ?_⟩
      · intro y₁ hy₁ y₂ hy₂
        obtain ⟨c₁, hc₁, h₁, hh₁, rfl⟩ := (hmemD y₁).mp hy₁
        obtain ⟨c₂, hc₂, h₂, hh₂, rfl⟩ := (hmemD y₂).mp hy₂
        exact (hmemD _).mpr ⟨c₁ + c₂, hC.2.1 _ hc₁ _ hc₂, h₁ + h₂, hH.2.1 _ hh₁ _ hh₂,
          by abel⟩
      · intro a y hy
        obtain ⟨c, hc, h, hh, rfl⟩ := (hmemD y).mp hy
        exact (hmemD _).mpr ⟨smulFq a c, hC.2.2 a c hc, smulFq a h, hH.2.2 a h hh,
          (smulFq_add a c h).symm⟩
    have hsub : C ∪ H ⊆ D := Finset.union_subset
      (fun c hc => (hmemD c).mpr ⟨c, hc, 0, hH.1, add_zero c⟩)
      (fun h hh => (hmemD h).mpr ⟨0, hC.1, h, hh, zero_add h⟩)
    exact (hmemD x).mp (spanFq_subset_of hD hsub hx)
  · rintro ⟨c, hc, h, hh, rfl⟩
    exact (isSubspaceFq_spanFq _).2.1 c (subset_spanFq _ (Finset.mem_union_left _ hc))
      h (subset_spanFq _ (Finset.mem_union_right _ hh))

theorem modular_drop_spanFq {C C' H : Finset (VecFq K)}
    (hC : spanFq C = C) (hC' : spanFq C' = C') (hH : spanFq H = H) (hCC' : C ⊆ C')
    (hnot : ¬ (C' ∩ spanFq (C ∪ H) ⊆ C)) : ∃ h ∈ H, h ∈ C' ∧ h ∉ C := by
  have hCs := spanFq_eq_self_iff.mp hC
  have hC's := spanFq_eq_self_iff.mp hC'
  have hHs := spanFq_eq_self_iff.mp hH
  obtain ⟨z, hz, hzC⟩ := Finset.not_subset.mp hnot
  obtain ⟨hzC', hzspan⟩ := Finset.mem_inter.mp hz
  obtain ⟨c, hc, h, hh, rfl⟩ := (mem_spanFq_union_iff hCs hHs).mp hzspan
  refine ⟨h, hh, ?_, fun hhC => hzC (hCs.2.1 c hc h hhC)⟩
  have hsub := hC's.sub_mem hzC' (hCC' hc)
  rwa [add_sub_cancel_left] at hsub

theorem coord_eq_zero_of_mem_spanFq {T : Finset (VecFq K)} {k : ℕ} (hT : ∀ v ∈ T, v k = 0)
    {x : VecFq K} (hx : x ∈ spanFq T) : x k = 0 := by
  obtain ⟨c, rfl⟩ := mem_spanFq.mp hx
  rw [sum_apply_fq]
  exact Finset.sum_eq_zero fun v hv => by rw [smulFq_apply, hT v hv, mul_zero]

/-! ### Codimension-one steps and back-and-forth extension -/

omit [Fintype K] [DecidableEq K] in
/-- A proper subspace `C ⊊ A` lies in a hyperplane `A₀` of `A`: every `x ∈ A` is `c • a₀ + u` for
some `c : K` and `u ∈ A₀`. -/
private theorem exists_codim_one_fq [Finite K] {C A : Finset (VecFq K)} (hC : IsSubspaceFq C)
    (hA : IsSubspaceFq A) (hCA : C ⊆ A) (hne : C ≠ A) :
    ∃ A₀ a₀, IsSubspaceFq A₀ ∧ C ⊆ A₀ ∧ A₀ ⊆ A ∧ A₀.card < A.card ∧ a₀ ∈ A ∧ a₀ ∉ A₀ ∧
      ∀ x ∈ A, ∃ c : K, ∃ u ∈ A₀, x = smulFq c a₀ + u := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  let ℒ := A.powerset.filter fun W => IsSubspaceFq W ∧ C ⊆ W ∧ W ≠ A
  have hC_mem : C ∈ ℒ :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hCA, hC, Finset.Subset.rfl, hne⟩
  obtain ⟨A₀, hA₀_mem, hA₀_max⟩ := Finset.exists_max_image ℒ Finset.card ⟨C, hC_mem⟩
  obtain ⟨hA₀_pow, hA₀_sub, hCA₀, hA₀_ne⟩ := Finset.mem_filter.mp hA₀_mem
  have hA₀A : A₀ ⊆ A := Finset.mem_powerset.mp hA₀_pow
  have hA₀_ssub : A₀ ⊂ A := ⟨hA₀A, fun h => hA₀_ne (Finset.Subset.antisymm hA₀A h)⟩
  obtain ⟨a₀, ha₀A, ha₀_not⟩ := Finset.exists_of_ssubset hA₀_ssub
  have hA₀W₁ : A₀ ⊆ spanFq (insert a₀ A₀) := (Finset.subset_insert a₀ A₀).trans (subset_spanFq _)
  have hW₁A : spanFq (insert a₀ A₀) ⊆ A := spanFq_subset_of hA (Finset.insert_subset ha₀A hA₀A)
  have hW₁_eq : spanFq (insert a₀ A₀) = A := by
    by_contra hW₁_ne
    have hW₁_mem : spanFq (insert a₀ A₀) ∈ ℒ := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr hW₁A, isSubspaceFq_spanFq _, hCA₀.trans hA₀W₁, hW₁_ne⟩
    have hlt : A₀.card < (spanFq (insert a₀ A₀)).card := Finset.card_lt_card
      ⟨hA₀W₁, fun h => ha₀_not (h (subset_spanFq _ (Finset.mem_insert_self a₀ A₀)))⟩
    exact Nat.not_lt.mpr (hA₀_max _ hW₁_mem) hlt
  refine ⟨A₀, a₀, hA₀_sub, hCA₀, hA₀A, Finset.card_lt_card hA₀_ssub, ha₀A, ha₀_not,
    fun x hx => ?_⟩
  rw [← hW₁_eq] at hx
  obtain ⟨c, rfl⟩ := mem_spanFq.mp hx
  rw [Finset.sum_insert ha₀_not]
  exact ⟨c a₀, _, hA₀_sub.lincomb_mem Finset.Subset.rfl c, rfl⟩

omit [Fintype K] [DecidableEq K] in
/-- **Back-and-forth homogeneity of `(K^(ℕ), +, (c • ·), 0)`.** Every injective `K`-linear map
defined on a finite subspace `A` extends to an automorphism. -/
theorem exists_relAut_extending [Finite K] {A : Finset (VecFq K)} (hA : IsSubspaceFq A)
    {f : VecFq K → VecFq K} (hf_add : ∀ u ∈ A, ∀ v ∈ A, f (u + v) = f u + f v)
    (hf_smul : ∀ (c : K), ∀ u ∈ A, f (smulFq c u) = smulFq c (f u))
    (hf_inj : Set.InjOn f (A : Set (VecFq K))) : ∃ g : VecFqAut K, ∀ a ∈ A, g • a = f a := by
  classical
  have hstrong : ∀ (n : ℕ) {A : Finset (VecFq K)}, IsSubspaceFq A → A.card ≤ n →
      ∀ {f : VecFq K → VecFq K}, (∀ u ∈ A, ∀ v ∈ A, f (u + v) = f u + f v) →
      (∀ (c : K), ∀ u ∈ A, f (smulFq c u) = smulFq c (f u)) →
      Set.InjOn f (A : Set (VecFq K)) → ∃ g : VecFqAut K, ∀ a ∈ A, g • a = f a := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A hA hcard f hf_add hf_smul hf_inj
      have hf0 : f 0 = 0 := by
        have h := hf_smul 0 0 hA.1
        rwa [zero_smulFq, zero_smulFq] at h
      by_cases hA0 : ({0} : Finset (VecFq K)) = A
      · refine ⟨1, fun a ha => ?_⟩
        rw [← hA0] at ha
        rw [Finset.mem_singleton.mp ha, one_smul, hf0]
      · obtain ⟨A₀, a₀, hA₀, -, hA₀A, hA₀_lt, ha₀A, ha₀_not, hdec⟩ :=
          exists_codim_one_fq isSubspaceFq_zero hA (Finset.singleton_subset_iff.mpr hA.1) hA0
        obtain ⟨g₀, hg₀⟩ := ih A₀.card (lt_of_lt_of_le hA₀_lt hcard) hA₀ le_rfl
          (fun u hu v hv => hf_add u (hA₀A hu) v (hA₀A hv))
          (fun c u hu => hf_smul c u (hA₀A hu)) (hf_inj.mono (Finset.coe_subset.mpr hA₀A))
        have hb₀_not : g₀⁻¹ • f a₀ ∉ A₀ := by
          intro hb₀
          have hEq : f a₀ = f (g₀⁻¹ • f a₀) := by
            rw [← hg₀ _ hb₀, smul_inv_smul]
          exact ha₀_not
            (hf_inj (Finset.mem_coe.mpr ha₀A) (Finset.mem_coe.mpr (hA₀A hb₀)) hEq ▸ hb₀)
        obtain ⟨σ, hσ_fix, hσ_a₀⟩ := exists_aut_fix_move hA₀ ha₀_not hb₀_not
        refine ⟨g₀ * σ, fun x hx => ?_⟩
        obtain ⟨c, u, hu, rfl⟩ := hdec x hx
        rw [mul_smul, aut_add, aut_smulFq, hσ_a₀, hσ_fix u hu, aut_add, aut_smulFq,
          smul_inv_smul, hg₀ u hu, hf_add _ (hA.2.2 c a₀ ha₀A) u (hA₀A hu), hf_smul c a₀ ha₀A]
  exact hstrong A.card hA le_rfl hf_add hf_smul hf_inj

/-! ### The `ModClosureSystem` axioms for `VecFq K` -/

/-- Axiom `exists_fixing_eq_of_agree` for `VecFq K`, via the well-defined injective linear map
`b + g₁ a ↦ b + g₂ a` on `span (B ∪ g₁ A)`. -/
theorem exists_fixing_eq_of_agree_fq {B A : Finset (VecFq K)} (hB : spanFq B = B)
    (hA : spanFq A = A) (g₁ g₂ : VecFqAut K)
    (hagree : ∀ u ∈ A, (g₁ • u ∈ B ↔ g₂ • u ∈ B) ∧ (g₁ • u ∈ B → g₁ • u = g₂ • u)) :
    ∃ σ : VecFqAut K, (∀ b ∈ B, σ • b = b) ∧ ∀ u ∈ A, σ • (g₁ • u) = g₂ • u := by
  have hBs := spanFq_eq_self_iff.mp hB
  have hAs := spanFq_eq_self_iff.mp hA
  have hA₁ : IsSubspaceFq (A.image (g₁ • ·)) := hAs.image_smul g₁
  have hdec : ∀ x ∈ spanFq (B ∪ A.image (g₁ • ·)), ∃ b ∈ B, ∃ a ∈ A, b + g₁ • a = x := by
    intro x hx
    obtain ⟨b, hb, y, hy, rfl⟩ := (mem_spanFq_union_iff hBs hA₁).mp hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
    exact ⟨b, hb, a, ha, rfl⟩
  have hmem : ∀ b ∈ B, ∀ a ∈ A, b + g₁ • a ∈ spanFq (B ∪ A.image (g₁ • ·)) :=
    fun b hb a ha => (mem_spanFq_union_iff hBs hA₁).mpr ⟨b, hb, g₁ • a,
      Finset.mem_image_of_mem _ ha, rfl⟩
  have hwd : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, ∀ a' ∈ A,
      b + g₁ • a = b' + g₁ • a' → b + g₂ • a = b' + g₂ • a' := by
    intro b hb b' hb' a ha a' ha' h
    have hu : a - a' ∈ A := hAs.sub_mem ha ha'
    have hg₁u : g₁ • (a - a') = b' - b := by
      rw [aut_sub, sub_eq_sub_iff_add_eq_add, add_comm]
      exact h
    have hmemB : g₁ • (a - a') ∈ B := by rw [hg₁u]; exact hBs.sub_mem hb' hb
    have heq := (hagree _ hu).2 hmemB
    have hg₂u : g₂ • a - g₂ • a' = b' - b := by rw [← aut_sub, ← heq, hg₁u]
    rw [sub_eq_sub_iff_add_eq_add] at hg₂u
    rw [add_comm]
    exact hg₂u
  have hwd' : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, ∀ a' ∈ A,
      b + g₂ • a = b' + g₂ • a' → b + g₁ • a = b' + g₁ • a' := by
    intro b hb b' hb' a ha a' ha' h
    have hu : a - a' ∈ A := hAs.sub_mem ha ha'
    have hg₂u : g₂ • (a - a') = b' - b := by
      rw [aut_sub, sub_eq_sub_iff_add_eq_add, add_comm]
      exact h
    have hmemB : g₁ • (a - a') ∈ B := (hagree _ hu).1.mpr (by rw [hg₂u]; exact hBs.sub_mem hb' hb)
    have heq := (hagree _ hu).2 hmemB
    have hg₁u : g₁ • a - g₁ • a' = b' - b := by rw [← aut_sub, heq, hg₂u]
    rw [sub_eq_sub_iff_add_eq_add] at hg₁u
    rw [add_comm]
    exact hg₁u
  let f : VecFq K → VecFq K := fun x =>
    if hx : x ∈ spanFq (B ∪ A.image (g₁ • ·)) then
      (hdec x hx).choose + g₂ • (hdec x hx).choose_spec.2.choose
    else 0
  have hf_spec : ∀ b ∈ B, ∀ a ∈ A, f (b + g₁ • a) = b + g₂ • a := by
    intro b hb a ha
    have hx := hmem b hb a ha
    have hb' := (hdec _ hx).choose_spec.1
    have ha' := (hdec _ hx).choose_spec.2.choose_spec.1
    have heq := (hdec _ hx).choose_spec.2.choose_spec.2
    simp only [f, hx, ↓reduceDIte]
    exact hwd _ hb' b hb _ ha' a ha heq
  have hf_add : ∀ x ∈ spanFq (B ∪ A.image (g₁ • ·)), ∀ y ∈ spanFq (B ∪ A.image (g₁ • ·)),
      f (x + y) = f x + f y := by
    intro x hx y hy
    obtain ⟨b₁, hb₁, a₁, ha₁, rfl⟩ := hdec x hx
    obtain ⟨b₂, hb₂, a₂, ha₂, rfl⟩ := hdec y hy
    have hsum : (b₁ + g₁ • a₁) + (b₂ + g₁ • a₂) = (b₁ + b₂) + g₁ • (a₁ + a₂) := by
      rw [aut_add]; abel
    rw [hsum, hf_spec _ (hBs.2.1 _ hb₁ _ hb₂) _ (hAs.2.1 _ ha₁ _ ha₂), hf_spec _ hb₁ _ ha₁,
      hf_spec _ hb₂ _ ha₂, aut_add]
    abel
  have hf_smul : ∀ (c : K), ∀ x ∈ spanFq (B ∪ A.image (g₁ • ·)),
      f (smulFq c x) = smulFq c (f x) := by
    intro c x hx
    obtain ⟨b, hb, a, ha, rfl⟩ := hdec x hx
    have hsm : smulFq c (b + g₁ • a) = smulFq c b + g₁ • smulFq c a := by
      rw [smulFq_add, aut_smulFq]
    rw [hsm, hf_spec _ (hBs.2.2 c b hb) _ (hAs.2.2 c a ha), hf_spec _ hb _ ha, smulFq_add,
      aut_smulFq]
  have hf_inj : Set.InjOn f (spanFq (B ∪ A.image (g₁ • ·)) : Set (VecFq K)) := by
    intro x hx y hy hxy
    obtain ⟨b₁, hb₁, a₁, ha₁, rfl⟩ := hdec x (Finset.mem_coe.mp hx)
    obtain ⟨b₂, hb₂, a₂, ha₂, rfl⟩ := hdec y (Finset.mem_coe.mp hy)
    rw [hf_spec _ hb₁ _ ha₁, hf_spec _ hb₂ _ ha₂] at hxy
    exact hwd' _ hb₁ _ hb₂ _ ha₁ _ ha₂ hxy
  obtain ⟨σ, hσ⟩ := exists_relAut_extending (isSubspaceFq_spanFq _) hf_add hf_smul hf_inj
  refine ⟨σ, fun b hb => ?_, fun u hu => ?_⟩
  · have h := hσ _ (hmem b hb 0 hAs.1)
    rw [hf_spec _ hb _ hAs.1, aut_zero, add_zero, aut_zero, add_zero] at h
    exact h
  · have h := hσ _ (hmem 0 hBs.1 u hu)
    rw [hf_spec _ hBs.1 _ hu, zero_add, zero_add] at h
    exact h

/-- Axiom `exists_fresh` for `VecFq K`: move `span (C ∪ A)` over `C` so that it meets
`span (C ∪ B)` only inside `C`, one fresh coordinate per codimension-one step. -/
theorem exists_fresh_fq {C A B : Finset (VecFq K)} (hC : spanFq C = C) (_hA : spanFq A = A)
    (_hB : spanFq B = B) :
    ∃ g : VecFqAut K, (∀ c ∈ C, g • c = c) ∧ Disjoint ((A \ C).image (g • ·)) (B \ C) := by
  have hCs := spanFq_eq_self_iff.mp hC
  have hstrong : ∀ (n : ℕ) {A' : Finset (VecFq K)}, IsSubspaceFq A' → C ⊆ A' → A'.card ≤ n →
      ∃ g : VecFqAut K, (∀ c ∈ C, g • c = c) ∧
        ∀ x ∈ A', g • x ∈ spanFq (C ∪ B) → g • x ∈ C := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro A' hA' hCA' hcard
      by_cases hEq : C = A'
      · subst hEq
        exact ⟨1, fun c _ => one_smul _ c, fun x hx _ => by rw [one_smul]; exact hx⟩
      · obtain ⟨A₀, a₀, hA₀, hCA₀, -, hA₀_lt, -, ha₀_not, hdec⟩ :=
          exists_codim_one_fq hCs hA' hCA' hEq
        obtain ⟨g₀, hg₀C, hg₀E⟩ := ih A₀.card (lt_of_lt_of_le hA₀_lt hcard) hA₀ hCA₀ le_rfl
        have hA₀' : IsSubspaceFq (A₀.image (g₀ • ·)) := hA₀.image_smul g₀
        have hw_not : g₀ • a₀ ∉ A₀.image (g₀ • ·) := fun h => by
          obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp h
          exact ha₀_not (MulAction.injective g₀ hveq ▸ hv)
        obtain ⟨k, hk⟩ := exists_fresh_coord
          (insert (g₀ • a₀) (A₀.image (g₀ • ·) ∪ spanFq (C ∪ B)))
        obtain ⟨τ, hτ_fix, hτ_w⟩ := exists_aut_move_to_fresh hA₀' hw_not
          (fun u hu => hk u (Finset.mem_insert_of_mem (Finset.mem_union_left _ hu)))
          (hk _ (Finset.mem_insert_self _ _))
        refine ⟨τ * g₀, fun c hc => ?_, fun x hx hxE => ?_⟩
        · rw [mul_smul, hg₀C c hc]
          exact hτ_fix c (Finset.mem_image.mpr ⟨c, hCA₀ hc, hg₀C c hc⟩)
        · obtain ⟨c, u, hu, rfl⟩ := hdec x hx
          have hgu : g₀ • u ∈ A₀.image (g₀ • ·) := Finset.mem_image_of_mem _ hu
          have hval : (τ * g₀) • (smulFq c a₀ + u) = smulFq c (stdFq k) + g₀ • u := by
            rw [mul_smul, aut_add, aut_smulFq, aut_add, aut_smulFq, hτ_w, hτ_fix _ hgu]
          rw [hval] at hxE ⊢
          have hcoord : (smulFq c (stdFq k) + g₀ • u) k = 0 :=
            hk _ (Finset.mem_insert_of_mem (Finset.mem_union_right _ hxE))
          rw [Finsupp.add_apply, smulFq_apply, stdFq_self, mul_one,
            hk _ (Finset.mem_insert_of_mem (Finset.mem_union_left _ hgu)), add_zero] at hcoord
          rw [hcoord, zero_smulFq, zero_add] at hxE
          rw [hcoord, zero_smulFq, zero_add]
          exact hg₀E u hu hxE
  obtain ⟨g, hgC, hgE⟩ := hstrong _ (isSubspaceFq_spanFq (C ∪ A))
    (Finset.subset_union_left.trans (subset_spanFq _)) le_rfl
  refine ⟨g, hgC, Finset.disjoint_left.mpr fun y hy1 hy2 => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy1
  obtain ⟨hxA, -⟩ := Finset.mem_sdiff.mp hx
  obtain ⟨hyB, hyC⟩ := Finset.mem_sdiff.mp hy2
  exact hyC (hgE x (subset_spanFq _ (Finset.mem_union_right _ hxA))
    (subset_spanFq _ (Finset.mem_union_right _ hyB)))

/-- Axiom `exists_universal` for `VecFq K`: every subspace of size at most `N` moves into
`span {e₀, …, e_{N-1}}`. -/
theorem exists_universal_fq (N : ℕ) :
    ∃ S₀ : Finset (VecFq K), spanFq S₀ = S₀ ∧ S₀.card ≤ Fintype.card K ^ N ∧
      ∀ S : Finset (VecFq K), spanFq S = S → S.card ≤ N →
        ∃ g : VecFqAut K, S.image (g • ·) ⊆ S₀ := by
  have hstrong : ∀ (n : ℕ) {S : Finset (VecFq K)}, IsSubspaceFq S → S.card ≤ n →
      ∃ g : VecFqAut K, ∃ m, m < S.card ∧ ∀ x ∈ S, ∀ j, m ≤ j → (g • x) j = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro S hS hcard
      by_cases hS0 : ({0} : Finset (VecFq K)) = S
      · refine ⟨1, 0, ?_, fun x hx j _ => ?_⟩
        · rw [← hS0, Finset.card_singleton]; exact Nat.zero_lt_one
        · rw [← hS0] at hx
          rw [Finset.mem_singleton.mp hx, one_smul]
          simp
      · obtain ⟨S₀, a₀, hS₀, -, -, hS₀_lt, -, ha₀_not, hdec⟩ :=
          exists_codim_one_fq isSubspaceFq_zero hS (Finset.singleton_subset_iff.mpr hS.1) hS0
        obtain ⟨g₀, m₀, hm₀, hg₀⟩ := ih S₀.card (lt_of_lt_of_le hS₀_lt hcard) hS₀ le_rfl
        have hD : IsSubspaceFq (S₀.image (g₀ • ·)) := hS₀.image_smul g₀
        have hw_not : g₀ • a₀ ∉ S₀.image (g₀ • ·) := fun h => by
          obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp h
          exact ha₀_not (MulAction.injective g₀ hveq ▸ hv)
        have he_not : (stdFq m₀ : VecFq K) ∉ S₀.image (g₀ • ·) := fun h => by
          obtain ⟨v, hv, hveq⟩ := Finset.mem_image.mp h
          have h0 := hg₀ v hv m₀ le_rfl
          rw [hveq, stdFq_self] at h0
          exact one_ne_zero h0
        obtain ⟨σ, hσ_fix, hσ⟩ := exists_aut_fix_move hD hw_not he_not
        refine ⟨σ * g₀, m₀ + 1, by omega, fun x hx j hj => ?_⟩
        obtain ⟨c, u, hu, rfl⟩ := hdec x hx
        have hgu : g₀ • u ∈ S₀.image (g₀ • ·) := Finset.mem_image_of_mem _ hu
        rw [mul_smul, aut_add, aut_smulFq, aut_add, aut_smulFq, hσ, hσ_fix _ hgu,
          Finsupp.add_apply, smulFq_apply, stdFq_ne (show j ≠ m₀ by omega), mul_zero, zero_add]
        exact hg₀ u hu j (by omega)
  let E : Finset (VecFq K) := (Finset.range N).image stdFq
  have hE_card : E.card ≤ N := Finset.card_image_le.trans (Finset.card_range N).le
  refine ⟨spanFq E, spanFq_idem E,
    (card_spanFq_le E).trans (Nat.pow_le_pow_right Fintype.card_pos hE_card), ?_⟩
  intro S hS hScard
  obtain ⟨g, m, hm, hg⟩ := hstrong S.card (spanFq_eq_self_iff.mp hS) le_rfl
  refine ⟨g, fun y hy => ?_⟩
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  have hrepr : g • x = ∑ j ∈ Finset.range N, smulFq ((g • x) j) (stdFq j) := by
    ext n
    rw [sum_apply_fq, Finset.sum_eq_single n]
    · rw [smulFq_apply, stdFq_self, mul_one]
    · intro j _ hjn
      rw [smulFq_apply, stdFq_ne (Ne.symm hjn), mul_zero]
    · intro hn
      rw [smulFq_apply, stdFq_self, mul_one]
      exact hg x hx n (by rw [Finset.mem_range] at hn; omega)
  rw [hrepr]
  exact (isSubspaceFq_spanFq E).sum_mem _ _ fun j hj =>
    (isSubspaceFq_spanFq E).2.2 _ _ (subset_spanFq E (Finset.mem_image_of_mem _ hj))

end VecFq

/-- **The non-distributive `ModClosureSystem` on `(K^(ℕ), +, (c • ·), 0)`** for a finite field `K`:
`cl = spanFq`, `clBound n = |K| ^ n`, `univBound N = |K| ^ N`. -/
noncomputable def VecFq.modClosureSystem (K : Type u) [Field K] [Fintype K] [DecidableEq K] :
    ModClosureSystem (VecFqAut K) (VecFq K) where
  cl := VecFq.spanFq
  subset_cl := VecFq.subset_spanFq
  cl_mono := VecFq.spanFq_mono
  cl_idem := VecFq.spanFq_idem
  cl_smul := VecFq.spanFq_smul
  smul_eq_of_mem_cl := VecFq.smul_eq_of_mem_spanFq
  clBound n := Fintype.card K ^ n
  clBound_mono := fun _ _ h => Nat.pow_le_pow_right Fintype.card_pos h
  card_cl_le := VecFq.card_spanFq_le
  support_inter := fun hU hS g hg =>
    ModClosureSystem.support_inter_of_fresh_of_agree VecFq.spanFq VecFq.spanFq_smul
      VecFq.exists_fresh_fq VecFq.exists_fixing_eq_of_agree_fq hU hS g hg
  exists_fresh := VecFq.exists_fresh_fq
  exists_fixing_eq_of_agree := VecFq.exists_fixing_eq_of_agree_fq
  modular_drop := VecFq.modular_drop_spanFq
  univBound N := Fintype.card K ^ N
  exists_universal := VecFq.exists_universal_fq

/-! ### Orbit-finite Myhill–Nerode collapse from a modular closure system -/

section ModCollapse

variable {Sig : ℕ → Type*} {Atom : Type*} {M : RelStructure Sig Atom}
  {G Imag : Type*} [Group G] [MulAction G Imag] [DecidableEq Imag]

/-- Orbit bound `q * (univBound (clBound r) + 1) ^ r` on configurations with `q` control states
and `r` registers, read off a universal closed container. -/
def modConfigOrbitBound (clBound univBound : ℕ → ℕ) (q r : ℕ) : ℕ :=
  q * (univBound (clBound r) + 1) ^ r

/-- Myhill–Nerode orbit bound for a complementary pair of NRAs with `(q₁, r₁)` and `(q₂, r₂)`
control states and registers. -/
def modNerodeOrbitBound (clBound univBound : ℕ → ℕ) (q₁ r₁ q₂ r₂ : ℕ) : ℕ :=
  ModClosureSystem.modSplitOrbitBound clBound univBound
    (modConfigOrbitBound clBound univBound q₁ r₁ + modConfigOrbitBound clBound univBound q₂ r₂)
    (clBound (max r₁ r₂))

private theorem configLang_fixed_of_fix [DecidableEq Atom] {S Q : Type*} {r : ℕ}
    (Aut : RegisterAutomaton M S Q r) (c : Config Q Atom r) (π : RelAut M)
    (hπ : ∀ a ∈ c.atoms, π • a = a) :
    π • DataWord.ofLang (Aut.configLang c) = DataWord.ofLang (Aut.configLang c) := by
  have hgc : π • c = c := Config.ext rfl (funext fun i => by
    change Option.map (π • ·) (c.regs i) = c.regs i
    cases h : c.regs i with
    | none => rfl
    | some a =>
      have ha : a ∈ c.atoms := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [h]⟩
      exact congrArg some (hπ a ha))
  have h1 := Aut.configLang_smul π c
  rw [hgc] at h1
  exact (DataWord.smul_ofLang π (Aut.configLang c)).trans (congrArg DataWord.ofLang h1.symm)

/-- Every configuration moves, under the image of `G`, into a finite palette of size
`modConfigOrbitBound`: its closed support is carried into a universal container. -/
theorem exists_palette_config (φ : G →* RelAut M) (sys : ModClosureSystem G Imag)
    (e : Atom → Imag) (he_inj : Function.Injective e)
    (he : ∀ (g : G) (a : Atom), e (φ g • a) = g • e a) (Q : Type*) [Finite Q] (r : ℕ) :
    ∃ P : Finset (Config Q Atom r),
      P.card ≤ modConfigOrbitBound sys.clBound sys.univBound (Nat.card Q) r ∧
        ∀ c : Config Q Atom r, ∃ g : G, φ g • c ∈ P := by
  classical
  let _ := Fintype.ofFinite Q
  obtain ⟨S₀, -, hS₀card, hS₀univ⟩ := sys.exists_universal (sys.clBound r)
  let T : Finset Atom := S₀.preimage e fun _ _ _ _ h => he_inj h
  have hT_card : T.card ≤ S₀.card := by
    rw [← Finset.card_image_of_injective T he_inj]
    exact Finset.card_le_card fun x hx => by
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
      exact Finset.mem_preimage.mp ha
  let col : Finset (Option Atom) := insert none (T.image some)
  have hcol : col.card ≤ sys.univBound (sys.clBound r) + 1 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      (Finset.card_image_le.trans (hT_card.trans hS₀card)) 1)
  let P : Finset (Config Q Atom r) :=
    ((Finset.univ : Finset Q) ×ˢ Fintype.piFinset fun _ : Fin r => col).image
      fun qf => ⟨qf.1, qf.2⟩
  refine ⟨P, ?_, fun c => ?_⟩
  · calc P.card ≤ ((Finset.univ : Finset Q) ×ˢ Fintype.piFinset fun _ : Fin r => col).card :=
          Finset.card_image_le
      _ = Fintype.card Q * col.card ^ r := by
          rw [Finset.card_product, Finset.card_univ, Fintype.card_piFinset, Finset.prod_const,
            Finset.card_univ, Fintype.card_fin]
      _ ≤ Nat.card Q * (sys.univBound (sys.clBound r) + 1) ^ r := by
          rw [Nat.card_eq_fintype_card]
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hcol r)
  · let U : Finset Imag := sys.cl (c.atoms.image e)
    have hU_card : U.card ≤ sys.clBound r :=
      (sys.card_cl_le _).trans (sys.clBound_mono (Finset.card_image_le.trans c.card_atoms_le))
    obtain ⟨g, hg⟩ := hS₀univ U (sys.isClosed_cl _) hU_card
    refine ⟨g, Finset.mem_image.mpr ⟨((φ g • c).state, (φ g • c).regs),
      Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun i => ?_⟩, rfl⟩⟩
    change (c.regs i).map (φ g • ·) ∈ col
    cases hci : c.regs i with
    | none => exact Finset.mem_insert_self _ _
    | some a =>
      refine Finset.mem_insert_of_mem (Finset.mem_image_of_mem some (Finset.mem_preimage.mpr ?_))
      have ha : a ∈ c.atoms := Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, by simp [hci]⟩
      rw [he]
      exact hg (Finset.mem_image_of_mem _ (sys.subset_cl _ (Finset.mem_image_of_mem e ha)))

/-- **Orbit-finite Myhill–Nerode collapse from a modular closure system.** Let `φ : G →* RelAut M`
and let `sys` be a modular closure system on `(G, Imag)` into which the atoms embed
equivariantly (`e (φ g • a) = g • e a`). For every complementary pair of NRAs `A`, `B` over `M`,
the Myhill–Nerode quotient of `A.language` has at most `modNerodeOrbitBound` orbits under
`RelAut M`. -/
theorem hasAtMostOrbits_nerodeClass_of_modClosureSystem {S Q₁ Q₂ : Type*} [Finite Q₁]
    [Finite Q₂] {r₁ r₂ : ℕ} (φ : G →* RelAut M) (sys : ModClosureSystem G Imag)
    (e : Atom → Imag) (he_inj : Function.Injective e)
    (he : ∀ (g : G) (a : Atom), e (φ g • a) = g • e a)
    (A : RegisterAutomaton M S Q₁ r₁) (B : RegisterAutomaton M S Q₂ r₂)
    (hcompl : B.language = A.languageᶜ) :
    HasAtMostOrbits (RelAut M) (Set.univ : Set (DataNerodeClass A.language A.language_equivariant))
      (modNerodeOrbitBound sys.clBound sys.univBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) := by
  classical
  let L := A.language
  have hL_eqv := A.language_equivariant
  have hLc_eqv : IsEquivariantLang (RelAut M) Lᶜ := hcompl ▸ B.language_equivariant
  let X := DataWord S Atom
  let _ : MulAction G X := MulAction.compHom X φ
  have hfixAtom : ∀ (g : G) (a : Atom), g • e a = e a → φ g • a = a :=
    fun g a h => he_inj ((he g a).trans h)
  have : DclNominalSet G Imag X := ⟨fun w => ⟨(wordAtoms w.toList).image e, fun g hg =>
    DataWord.ext (actWord_eq_self_of_fix_wordAtoms fun a ha =>
      hfixAtom g a (hg (Finset.mem_coe.mpr (Finset.mem_image_of_mem e ha))))⟩⟩
  have hsupA : ∀ c : Config Q₁ Atom r₁, MulAction.Supports G ((c.atoms.image e : Finset Imag) :
      Set Imag) (DataWord.ofLang (A.configLang c)) := fun c g hg =>
    configLang_fixed_of_fix A c (φ g) fun a ha =>
      hfixAtom g a (hg (Finset.mem_coe.mpr (Finset.mem_image_of_mem e ha)))
  have hsupB : ∀ c : Config Q₂ Atom r₂, MulAction.Supports G ((c.atoms.image e : Finset Imag) :
      Set Imag) (DataWord.ofLang (B.configLang c)) := fun c g hg =>
    configLang_fixed_of_fix B c (φ g) fun a ha =>
      hfixAtom g a (hg (Finset.mem_coe.mpr (Finset.mem_image_of_mem e ha)))
  let cfgToFS : Config Q₁ Atom r₁ ⊕ Config Q₂ Atom r₂ → DclFSSet G Imag X
    | .inl c => ⟨DataWord.ofLang (A.configLang c), ⟨_, hsupA c⟩⟩
    | .inr c => ⟨DataWord.ofLang (B.configLang c), ⟨_, hsupB c⟩⟩
  have hcfg_eqv : ∀ (g : G) (c : Config Q₁ Atom r₁ ⊕ Config Q₂ Atom r₂),
      cfgToFS (Sum.map (φ g • ·) (φ g • ·) c) = g • cfgToFS c := by
    intro g c
    rcases c with c | c
    · ext w
      change w ∈ DataWord.ofLang (A.configLang (φ g • c)) ↔
        w ∈ φ g • DataWord.ofLang (A.configLang c)
      rw [A.configLang_smul, DataWord.smul_ofLang]
    · ext w
      change w ∈ DataWord.ofLang (B.configLang (φ g • c)) ↔
        w ∈ φ g • DataWord.ofLang (B.configLang c)
      rw [B.configLang_smul, DataWord.smul_ofLang]
  let ℱ : Set (DclFSSet G Imag X) := Set.range cfgToFS
  have hℱinv : ∀ g : G, ∀ {F}, F ∈ ℱ → g • F ∈ ℱ := by
    rintro g _ ⟨c, rfl⟩
    exact ⟨_, hcfg_eqv g c⟩
  obtain ⟨P₁, hP₁card, hP₁cov⟩ := exists_palette_config φ sys e he_inj he Q₁ r₁
  obtain ⟨P₂, hP₂card, hP₂cov⟩ := exists_palette_config φ sys e he_inj he Q₂ r₂
  have hℱorb : HasAtMostOrbits G ℱ
      (modConfigOrbitBound sys.clBound sys.univBound (Nat.card Q₁) r₁ +
        modConfigOrbitBound sys.clBound sys.univBound (Nat.card Q₂) r₂) := by
    refine ⟨(P₁.image fun c => cfgToFS (.inl c)) ∪ (P₂.image fun c => cfgToFS (.inr c)),
      (Finset.card_union_le _ _).trans (Nat.add_le_add (Finset.card_image_le.trans hP₁card)
        (Finset.card_image_le.trans hP₂card)), ?_, ?_⟩
    · intro F hF
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hF) with hF | hF
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hF
        exact ⟨Sum.inl c, rfl⟩
      · obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hF
        exact ⟨Sum.inr c, rfl⟩
    · rintro _ ⟨c, rfl⟩
      rcases c with c | c
      · obtain ⟨g, hg⟩ := hP₁cov c
        refine ⟨cfgToFS (.inl (φ g • c)), Finset.mem_union_left _ (Finset.mem_image_of_mem _ hg),
          g⁻¹, ?_⟩
        change g⁻¹ • cfgToFS (Sum.map (φ g • ·) (φ g • ·) (Sum.inl c)) = cfgToFS (.inl c)
        rw [hcfg_eqv, inv_smul_smul]
      · obtain ⟨g, hg⟩ := hP₂cov c
        refine ⟨cfgToFS (.inr (φ g • c)), Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg),
          g⁻¹, ?_⟩
        change g⁻¹ • cfgToFS (Sum.map (φ g • ·) (φ g • ·) (Sum.inr c)) = cfgToFS (.inr c)
        rw [hcfg_eqv, inv_smul_smul]
  have hℱdim : ∀ F ∈ ℱ, (sys.clSupp F).card ≤ sys.clBound (max r₁ r₂) := by
    rintro _ ⟨c, rfl⟩
    rcases c with c | c
    · have hsup : MulAction.Supports G ((c.atoms.image e : Finset Imag) : Set Imag)
          (cfgToFS (.inl c)) := DclFSSet.supports_iff_carrier.mpr (hsupA c)
      exact (Finset.card_le_card (sys.clSupp_subset_cl hsup)).trans ((sys.card_cl_le _).trans
        (sys.clBound_mono ((Finset.card_image_le.trans c.card_atoms_le).trans
          (le_max_left r₁ r₂))))
    · have hsup : MulAction.Supports G ((c.atoms.image e : Finset Imag) : Set Imag)
          (cfgToFS (.inr c)) := DclFSSet.supports_iff_carrier.mpr (hsupB c)
      exact (Finset.card_le_card (sys.clSupp_subset_cl hsup)).trans ((sys.card_cl_le _).trans
        (sys.clBound_mono ((Finset.card_image_le.trans c.card_atoms_le).trans
          (le_max_right r₁ r₂))))
  have hSplitsG : HasAtMostOrbits (RelAut M)
      {p : Set X × Set X | IsSplit (DclFSSet.carrier '' ℱ) p.1 p.2}
      (modNerodeOrbitBound sys.clBound sys.univBound (Nat.card Q₁) r₁ (Nat.card Q₂) r₂) :=
    hasAtMostOrbits_of_monoidHom φ (sys.hasAtMostOrbits_splits hℱinv hℱorb hℱdim)
  have hwordSplit : ∀ v : List (S × Atom),
      IsSplit (DclFSSet.carrier '' ℱ)
        (DataWord.ofLang (L.leftQuotient v)) (DataWord.ofLang (Lᶜ.leftQuotient v)) := by
    intro v
    have hdisj : Disjoint (DataWord.ofLang (L.leftQuotient v))
        (DataWord.ofLang (Lᶜ.leftQuotient v)) :=
      Set.disjoint_left.mpr fun _ hw₁ hw₂ => hw₂ hw₁
    have hcov : DataWord.ofLang (L.leftQuotient v) ∪ DataWord.ofLang (Lᶜ.leftQuotient v) =
        Set.univ := by
      ext w; simp only [Set.mem_union, DataWord.mem_ofLang, Language.mem_leftQuotient,
        Set.mem_univ, iff_true]; exact Classical.em _
    have hAfin := A.reachable_finite v
    have hBfin := B.reachable_finite v
    refine ⟨hcov, hdisj, ?_, ?_⟩
    · refine ⟨hAfin.toFinset.image fun c => DataWord.ofLang (A.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨cfgToFS (.inl c), ⟨Sum.inl c, rfl⟩, rfl⟩
      · ext w
        rw [DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (A.leftQuotient_language v)
        change (w.toList ∈ L.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ A.reachable v, (A.configLang c : Set (List (S × Atom)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hAfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (A.configLang c),
              Finset.mem_image_of_mem _ (hAfin.mem_toFinset.mpr hc), hwc⟩⟩
    · refine ⟨hBfin.toFinset.image fun c => DataWord.ofLang (B.configLang c), ?_, ?_⟩
      · intro K hK
        obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK)
        exact ⟨cfgToFS (.inr c), ⟨Sum.inr c, rfl⟩, rfl⟩
      · ext w
        rw [← hcompl, DataWord.mem_ofLang]
        have hq := congrArg (w.toList ∈ ·) (B.leftQuotient_language v)
        change (w.toList ∈ B.language.leftQuotient v) =
          (w.toList ∈ ⋃ c ∈ B.reachable v, (B.configLang c : Set (List (S × Atom)))) at hq
        rw [hq]
        exact ⟨fun hw => by
            obtain ⟨_, hK, hwK⟩ := Set.mem_iUnion₂.mp hw
            obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hK
            exact Set.mem_iUnion₂.mpr ⟨c, hBfin.mem_toFinset.mp hc, hwK⟩,
          fun hw => by
            obtain ⟨c, hc, hwc⟩ := Set.mem_iUnion₂.mp hw
            exact Set.mem_iUnion₂.mpr ⟨DataWord.ofLang (B.configLang c),
              Finset.mem_image_of_mem _ (hBfin.mem_toFinset.mpr hc), hwc⟩⟩
  let toSplit : DataNerodeClass L hL_eqv → Set X × Set X := fun q =>
    Quotient.lift (s := nerodeSetoid L)
      (fun v => (DataWord.ofLang (L.leftQuotient v), DataWord.ofLang (Lᶜ.leftQuotient v)))
      (fun u v huv => by
        have h1 : L.leftQuotient u = L.leftQuotient v := huv
        have h2 : Lᶜ.leftQuotient u = Lᶜ.leftQuotient v := by
          ext z; exact not_congr ((nerodeRel_iff.mp huv) z)
        exact Prod.ext (congrArg DataWord.ofLang h1) (congrArg DataWord.ofLang h2))
      q.toNerode
  have htoSplit_eqv : ∀ (g : RelAut M) (q : DataNerodeClass L hL_eqv),
      toSplit (g • q) = g • toSplit q := by
    rintro g ⟨q⟩
    induction q using Quotient.inductionOn with
    | _ v =>
      have hleft : ∀ (K : Language (S × Atom)), IsEquivariantLang (RelAut M) K →
          DataWord.ofLang (K.leftQuotient (actWord g v)) =
            g • DataWord.ofLang (K.leftQuotient v) := by
        intro K hK; ext w
        rw [Set.mem_smul_set_iff_inv_smul_mem, DataWord.mem_ofLang, DataWord.mem_ofLang,
          Language.mem_leftQuotient, Language.mem_leftQuotient]
        have h := isEquivariantLang_iff.mp hK g⁻¹ (actWord g v ++ w.toList)
        simpa [actWord_append, actWord_inv_cancel] using h.symm
      exact Prod.ext (hleft L hL_eqv) (hleft Lᶜ hLc_eqv)
  have htoSplit_inj : Set.InjOn toSplit (Set.univ : Set (DataNerodeClass L hL_eqv)) := by
    rintro ⟨q₁⟩ _ ⟨q₂⟩ _ hEq
    induction q₁ using Quotient.inductionOn with
    | _ v₁ =>
      induction q₂ using Quotient.inductionOn with
      | _ v₂ =>
        exact DataNerodeClass.ext (Quotient.sound
          (DataWord.ofLang_injective (congrArg Prod.fst hEq)))
  exact hSplitsG.of_injOn htoSplit_eqv (fun ⟨q⟩ _ => by
      induction q using Quotient.inductionOn with
      | _ v => exact hwordSplit v)
    htoSplit_inj (fun _ _ _ => Set.mem_univ _)

/-- **`NRA ∩ co-NRA` has an orbit-finite Myhill–Nerode quotient** over any structure whose
automorphisms are reached by a modular closure system with an equivariant atom embedding. -/
theorem orbitFinite_nerodeClass_of_modClosureSystem {S : Type*} (φ : G →* RelAut M)
    (sys : ModClosureSystem G Imag) (e : Atom → Imag) (he_inj : Function.Injective e)
    (he : ∀ (g : G) (a : Atom), e (φ g • a) = g • e a) {L : Language (S × Atom)}
    (hL : IsNRARecognizable M L) (hLc : IsNRARecognizable M Lᶜ) :
    ∃ hEqv : IsEquivariantLang (RelAut M) L,
      OrbitFinite (RelAut M) Atom (Set.univ : Set (DataNerodeClass L hEqv)) := by
  obtain ⟨r₁, _, Q₁, _, A, hAL⟩ := hL
  obtain ⟨r₂, _, Q₂, _, B, hBL⟩ := hLc
  subst hAL
  exact ⟨A.language_equivariant,
    (orbitFinite_iff_exists_hasAtMostOrbits fun _ => Set.smul_set_univ).mpr
      ⟨_, hasAtMostOrbits_nerodeClass_of_modClosureSystem φ sys e he_inj he A B hBL⟩⟩

/-- **Orbit-finite deterministic collapse for `NRA ∩ co-NRA`** over any structure whose
automorphisms are reached by a modular closure system with an equivariant atom embedding. -/
theorem exists_orbitFiniteDA_of_modClosureSystem.{w, v} {S : Type w} {Atom' : Type v}
    {M' : RelStructure Sig Atom'} (φ : G →* RelAut M')
    (sys : ModClosureSystem G Imag) (e : Atom' → Imag) (he_inj : Function.Injective e)
    (he : ∀ (g : G) (a : Atom'), e (φ g • a) = g • e a) {L : Language (S × Atom')}
    (hL : IsNRARecognizable M' L) (hLc : IsNRARecognizable M' Lᶜ) :
    ∃ (Q : Type (max w v)) (_ : MulAction (RelAut M') Q)
      (D : OrbitFiniteDA (RelAut M') Atom' S Q), D.accepts = L := by
  obtain ⟨hEqv, hOF⟩ := orbitFinite_nerodeClass_of_modClosureSystem φ sys e he_inj he hL hLc
  exact (orbitFinite_nerodeClass_iff_orbitFiniteDA hEqv).mp hOF

end ModCollapse

/-! ### `NRA ∩ co-NRA` over `(K^(ℕ), +, (c • ·), 0)` -/

section VecFqCollapse

variable {K : Type u} [Field K]

/-- Configurations of an `r`-register automaton over `vecFqStructure K` have at most
`Nat.card Q * (|K| ^ (|K| ^ r) + 1) ^ r` orbits under `Aut(K^(ℕ), +, (c • ·), 0)`. -/
theorem hasAtMostOrbits_config_vecFq [Fintype K] (Q : Type*) [Finite Q] (r : ℕ) :
    HasAtMostOrbits (VecFqAut K) (Set.univ : Set (Config Q (VecFq K) r))
      (Nat.card Q * (Fintype.card K ^ (Fintype.card K ^ r) + 1) ^ r) := by
  classical
  obtain ⟨P, hPcard, hPcov⟩ := exists_palette_config (MonoidHom.id (VecFqAut K))
    (VecFq.modClosureSystem K) id Function.injective_id (fun _ _ => rfl) Q r
  refine ⟨P, hPcard, Set.subset_univ _, fun c _ => ?_⟩
  obtain ⟨g, hg⟩ := hPcov c
  exact ⟨_, hg, g⁻¹, inv_smul_smul g c⟩

/-- **Orbit-finite Myhill–Nerode collapse over `(𝔽_q^(ℕ), +, (c • ·), 0)`.** If both `L` and
`Lᶜ` are NRA-recognizable over `vecFqStructure K` for a finite field `K`, the Myhill–Nerode
quotient of `L` is orbit-finite. -/
theorem orbitFinite_nerodeClass_of_nra_and_coNra_vecFq [Finite K] {S : Type*}
    {L : Language (S × VecFq K)} (hL : IsNRARecognizable (vecFqStructure K) L)
    (hLc : IsNRARecognizable (vecFqStructure K) Lᶜ) :
    ∃ hEqv : IsEquivariantLang (VecFqAut K) L,
      OrbitFinite (VecFqAut K) (VecFq K) (Set.univ : Set (DataNerodeClass L hEqv)) := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  exact orbitFinite_nerodeClass_of_modClosureSystem (MonoidHom.id (VecFqAut K))
    (VecFq.modClosureSystem K) id Function.injective_id (fun _ _ => rfl) hL hLc

/-- **Orbit-finite deterministic collapse over `(𝔽_q^(ℕ), +, (c • ·), 0)`.** Every language in
`NRA ∩ co-NRA` over `vecFqStructure K` is recognized by an orbit-finite deterministic nominal
automaton. -/
theorem exists_orbitFiniteDA_of_nra_and_coNra_vecFq.{w} [Finite K] {S : Type w}
    {L : Language (S × VecFq K)} (hL : IsNRARecognizable (vecFqStructure K) L)
    (hLc : IsNRARecognizable (vecFqStructure K) Lᶜ) :
    ∃ (Q : Type (max w u)) (_ : MulAction (VecFqAut K) Q)
      (D : OrbitFiniteDA (VecFqAut K) (VecFq K) S Q), D.accepts = L := by
  classical
  let _ : Fintype K := Fintype.ofFinite K
  exact exists_orbitFiniteDA_of_modClosureSystem (MonoidHom.id (VecFqAut K))
    (VecFq.modClosureSystem K) id Function.injective_id (fun _ _ => rfl) hL hLc

end VecFqCollapse

/-! ### Fibered vector spaces `A₁ × 𝔽₂^(ℕ)` via the wreath closure system -/

/-- Signature of the fibered `𝔽₂`-vector space: base equivalence `=₁`, fiberwise zero, and
fiberwise addition. -/
inductive GrassSig : ℕ → Type
  | eq₁ : GrassSig 2
  | zero : GrassSig 1
  | add : GrassSig 3

/-- The fibered vector space `A₁ × 𝔽₂^(ℕ)`: `(a, u) =₁ (b, v)` iff `a = b`; `(a, u)` is a fiber
zero iff `u = 0`; and `add(x, y, z)` iff `x, y, z` lie in one fiber and `x₂ + y₂ = z₂`. -/
def grassmannianEqStructure (A₁ : Type*) : RelStructure GrassSig (A₁ × VecF2) where
  interp
    | .eq₁, v => (v 0).1 = (v 1).1
    | .zero, v => (v 0).2 = 0
    | .add, v => (v 0).1 = (v 1).1 ∧ (v 1).1 = (v 2).1 ∧ (v 0).2 + (v 1).2 = (v 2).2

namespace GrassmannianEq

variable {A₁ : Type*}

/-- The wreath element `(σ, τ)` as a permutation of `A₁ × 𝔽₂^(ℕ)`. -/
def wreathEquiv (w : WreathGroup A₁ VecF2Aut) : Equiv.Perm (A₁ × VecF2) where
  toFun p := (w.perm p.1, w.fib p.1 • p.2)
  invFun p := (w.perm.symm p.1, (w.fib (w.perm.symm p.1))⁻¹ • p.2)
  left_inv p := by
    rcases p with ⟨a, u⟩
    change (w.perm.symm (w.perm a), (w.fib (w.perm.symm (w.perm a)))⁻¹ • w.fib a • u) = (a, u)
    rw [Equiv.symm_apply_apply, inv_smul_smul]
  right_inv p := by
    rcases p with ⟨b, v⟩
    change (w.perm (w.perm.symm b), w.fib (w.perm.symm b) • (w.fib (w.perm.symm b))⁻¹ • v) =
      (b, v)
    rw [Equiv.apply_symm_apply, smul_inv_smul]

/-- Every wreath element is an automorphism of `grassmannianEqStructure A₁`. -/
def ofWreath (w : WreathGroup A₁ VecF2Aut) : RelAut (grassmannianEqStructure A₁) where
  toEquiv := wreathEquiv w
  map_rel_iff' := fun {_} R v => by
    cases R with
    | eq₁ =>
      change w.perm (v 0).1 = w.perm (v 1).1 ↔ (v 0).1 = (v 1).1
      exact w.perm.injective.eq_iff
    | zero =>
      change w.fib (v 0).1 • (v 0).2 = 0 ↔ (v 0).2 = 0
      exact ⟨fun h => MulAction.injective (w.fib (v 0).1) (h.trans (VecF2.aut_zero _).symm),
        fun h => by rw [h]; exact VecF2.aut_zero _⟩
    | add =>
      change w.perm (v 0).1 = w.perm (v 1).1 ∧ w.perm (v 1).1 = w.perm (v 2).1 ∧
          w.fib (v 0).1 • (v 0).2 + w.fib (v 1).1 • (v 1).2 = w.fib (v 2).1 • (v 2).2 ↔
        (v 0).1 = (v 1).1 ∧ (v 1).1 = (v 2).1 ∧ (v 0).2 + (v 1).2 = (v 2).2
      rw [w.perm.injective.eq_iff, w.perm.injective.eq_iff]
      constructor
      · rintro ⟨h01, h12, hsum⟩
        refine ⟨h01, h12, ?_⟩
        rw [h01, h12, ← VecF2.aut_add] at hsum
        exact MulAction.injective _ hsum
      · rintro ⟨h01, h12, hsum⟩
        refine ⟨h01, h12, ?_⟩
        rw [h01, h12, ← VecF2.aut_add, hsum]

/-- The wreath group `VecF2Aut ≀ Equiv.Perm A₁` maps into `Aut(A₁ × 𝔽₂^(ℕ))`. -/
def grassmannianHom : WreathGroup A₁ VecF2Aut →* RelAut (grassmannianEqStructure A₁) where
  toFun := ofWreath
  map_one' := RelAut.ext (Equiv.ext fun p => Prod.ext rfl (one_smul _ p.2))
  map_mul' _ _ := RelAut.ext (Equiv.ext fun p => Prod.ext rfl (mul_smul _ _ p.2))

theorem grassmannianHom_smul (w : WreathGroup A₁ VecF2Aut) (p : A₁ × VecF2) :
    grassmannianHom w • p = (w.perm p.1, w.fib p.1 • p.2) := rfl

end GrassmannianEq

open GrassmannianEq in
/-- **Orbit-finite Myhill–Nerode collapse over the fibered vector space `A₁ × 𝔽₂^(ℕ)`.** Through
the wreath product `ModClosureSystem.wreath A₁ modClosureSystem_vecF2`, every language in
`NRA ∩ co-NRA` over `grassmannianEqStructure A₁` has an orbit-finite Myhill–Nerode quotient. -/
theorem orbitFinite_nerodeClass_of_nra_and_coNra_grassmannianEq {A₁ : Type*}
    [Infinite A₁] {S : Type*} {L : Language (S × (A₁ × VecF2))}
    (hL : IsNRARecognizable (grassmannianEqStructure A₁) L)
    (hLc : IsNRARecognizable (grassmannianEqStructure A₁) Lᶜ) :
    ∃ hEqv : IsEquivariantLang (RelAut (grassmannianEqStructure A₁)) L,
      OrbitFinite (RelAut (grassmannianEqStructure A₁)) (A₁ × VecF2)
        (Set.univ : Set (DataNerodeClass L hEqv)) := by
  classical
  exact orbitFinite_nerodeClass_of_modClosureSystem grassmannianHom
    (ModClosureSystem.wreath A₁ VecF2.modClosureSystem_vecF2) Sum.inr Sum.inr_injective
    (fun _ _ => rfl) hL hLc

open GrassmannianEq in
/-- **Orbit-finite deterministic collapse over `A₁ × 𝔽₂^(ℕ)`.** -/
theorem exists_orbitFiniteDA_of_nra_and_coNra_grassmannianEq.{w, v} {A₁ : Type v}
    [Infinite A₁] {S : Type w} {L : Language (S × (A₁ × VecF2))}
    (hL : IsNRARecognizable (grassmannianEqStructure A₁) L)
    (hLc : IsNRARecognizable (grassmannianEqStructure A₁) Lᶜ) :
    ∃ (Q : Type (max w v)) (_ : MulAction (RelAut (grassmannianEqStructure A₁)) Q)
      (D : OrbitFiniteDA (RelAut (grassmannianEqStructure A₁)) (A₁ × VecF2) S Q),
        D.accepts = L := by
  classical
  exact exists_orbitFiniteDA_of_modClosureSystem grassmannianHom
    (ModClosureSystem.wreath A₁ VecF2.modClosureSystem_vecF2) Sum.inr Sum.inr_injective
    (fun _ _ => rfl) hL hLc

end Cslib.Automata.Register
