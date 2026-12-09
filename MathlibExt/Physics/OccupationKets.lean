/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.InnerProductSpace.l2Space

/-!
# Occupation kets and ladder maps on the finite-particle domain

For a nonempty finite label type, occupations are unrestricted natural-valued functions.
Finite complex superpositions carry the conjugate-first coordinate inner product. The private
`MathlibExt.Physics.coordinateMap`, `MathlibExt.Physics.coordinateMap_inner`,
`MathlibExt.Physics.occupationCore`, and `MathlibExt.Physics.coordinateMap_dense` construct its
isometric dense inclusion into ℓ².
These declarations belong to the namespace `MathlibExt.Physics`.

## Main results

* `MathlibExt.Physics.occupationKets_ladderMaps` proves orthonormality, unit vacuum norm, and
  existence and uniqueness of creation, annihilation, and number maps on this domain.

Sources: David Tong, *Quantum Field Theory*, §2.1.1, Eqs. (2.84)–(2.92),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1,
and §2.4, Eqs. (2.123)–(2.126),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx1;
Michael Dine, *Free Scalar Fields*, §1, Eq. (4) and the following number-operator definition,
https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf.
Tong's repeatedly created kets can be unnormalized; the delta kets here have unit norm.
-/

public section

namespace MathlibExt.Physics

open scoped ComplexConjugate lp

private noncomputable def coordinateMap (S : Type*) : (S →₀ ℂ) →ₗ[ℂ] ℓ²(S, ℂ) where
  toFun v := ⟨(fun n => v n), (memℓp_zero (v.support.finite_toSet.subset
    (fun _ hn => Finsupp.mem_support_iff.mpr hn))).of_exponent_ge zero_le⟩
  map_add' v w := by ext n; rfl
  map_smul' c v := by ext n; rfl

private theorem coordinateMap_inner (S : Type*) (v w : S →₀ ℂ) :
    inner ℂ (coordinateMap S v) (coordinateMap S w) =
      v.sum (fun n c => conj c * w n) := by
  classical
  rw [lp.inner_eq_tsum]
  simp only [RCLike.inner_apply]
  change (∑' n, w n * conj (v n)) = ∑ n ∈ v.support, conj (v n) * w n
  rw [tsum_eq_sum (s := v.support) (fun n hn => by
    simp [Finsupp.notMem_support_iff.mp hn])]
  exact Finset.sum_congr rfl (fun n _ => mul_comm _ _)

@[instance_reducible]
private noncomputable def occupationCore (S : Type*) : InnerProductSpace.Core ℂ (S →₀ ℂ) where
  inner v w := inner ℂ (coordinateMap S v) (coordinateMap S w)
  conj_inner_symm v w := inner_conj_symm _ _
  re_inner_nonneg v := inner_self_nonneg
  add_left v w z := by rw [map_add, inner_add_left]
  smul_left v w c := by rw [map_smul, inner_smul_left]
  definite v hv := by
    have h : coordinateMap S v = 0 := inner_self_eq_zero.mp hv
    ext n
    exact congrArg (fun f : ℓ²(S, ℂ) => f n) h

private theorem coordinateMap_dense (S : Type*) : DenseRange (coordinateMap S) := by
  classical
  intro f
  apply mem_closure_of_tendsto (lp.hasSum_single (by simp) f)
  apply Filter.Eventually.of_forall
  intro s
  refine ⟨∑ n ∈ s, Finsupp.single n (f n), ?_⟩
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro n _
  ext m
  simp [coordinateMap, lp.single, Finsupp.single_apply, Pi.single_apply, eq_comm]

/-- For a nonempty finite label type `K`, occupations are unrestricted functions `K → ℕ`.
The finite-particle domain `D = (K → ℕ) →₀ ℂ` has the conjugate-first inner product
`v.sum (fun n c => conj c * w n)`, hence is linear in `w`. Its coordinate inclusion into
the complete Hilbert space `ℓ²(K → ℕ, ℂ)` is a linear isometry with dense range, so that
space is its completion.

The occupation kets are the delta functions `ket n = Finsupp.single n 1`, which are orthonormal;
the vacuum is `ket 0`, of norm one, and the unit occupation at `k` is `Pi.single k 1`.
There are unique complex-linear creation, annihilation, and number endomorphisms of `D` with
`creation k (ket n) = √(n k + 1) • ket (n + e k)`,
`annihilation k (ket n) = √(n k) • ket (n - e k)` when `0 < n k`, and zero when `n k = 0`.
The number operator is creation composed with annihilation, with annihilation applied first.
Finite support restricts superpositions, not the occupation of an individual oscillator.

Sources: David Tong, *Quantum Field Theory*, §2.1.1, Eqs. (2.84)–(2.92),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS1.SSS1,
and §2.4, Eqs. (2.123)–(2.126),
https://www.damtp.cam.ac.uk/user/tong/qft/qfthtml/S2.html#SS4.SSSx1;
Michael Dine, *Free Scalar Fields*, §1, Eq. (4) and the following number-operator definition,
https://scipp-legacy.pbsci.ucsc.edu/~dine/ph217/217_free_scalar.pdf.
Tong's repeatedly created kets can be unnormalized; the delta kets here have unit norm. -/
public theorem occupationKets_ladderMaps (K : Type*) [Fintype K] [Nonempty K]
    [DecidableEq K] :
    let S := K → ℕ
    let D := S →₀ ℂ
    let ket : S → D := fun n => Finsupp.single n 1
    let vacuum : D := ket 0
    let e : K → S := fun k => Pi.single k 1
    ∃ core : InnerProductSpace.Core ℂ D,
      (∀ v w : D, core.inner v w = v.sum (fun n c => conj c * w n)) ∧
      (letI := core
       letI : NormedAddCommGroup D := InnerProductSpace.Core.toNormedAddCommGroup
       letI : InnerProductSpace ℂ D := InnerProductSpace.ofCore core.toCore
       ∃ inclusion : D →ₗᵢ[ℂ] ℓ²(S, ℂ),
         (∀ (v : D) (n : S), inclusion v n = v n) ∧ DenseRange inclusion ∧
         (∀ n m : S, inner ℂ (ket n) (ket m) = if n = m then 1 else 0) ∧
         ‖vacuum‖ = 1 ∧
         ∃! operators : (K → Module.End ℂ D) × (K → Module.End ℂ D) ×
             (K → Module.End ℂ D),
           let creation := operators.1
           let annihilation := operators.2.1
           let number := operators.2.2
           (∀ (k : K) (n : S),
             creation k (ket n) = (Real.sqrt ((n k : ℝ) + 1) : ℂ) • ket (n + e k)) ∧
           (∀ (k : K) (n : S), 0 < n k →
             annihilation k (ket n) = (Real.sqrt (n k : ℝ) : ℂ) • ket (n - e k)) ∧
           (∀ (k : K) (n : S), n k = 0 → annihilation k (ket n) = 0) ∧
           (∀ k : K, number k = (creation k).comp (annihilation k)))
    := by
  classical
  dsimp only
  let S := K → ℕ
  let D := S →₀ ℂ
  let ket : S → D := fun n => Finsupp.single n 1
  let e : K → S := fun k => Pi.single k 1
  refine ⟨occupationCore S, coordinateMap_inner S, ?_⟩
  let : InnerProductSpace.Core ℂ D := occupationCore S
  let : NormedAddCommGroup D := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℂ)
  let : InnerProductSpace ℂ D := InnerProductSpace.ofCore (occupationCore S).toCore
  let inclusion : D →ₗᵢ[ℂ] ℓ²(S, ℂ) :=
    (coordinateMap S).isometryOfInner (fun _ _ => rfl)
  refine ⟨inclusion, (fun _ _ => rfl), coordinateMap_dense S, ?_, ?_, ?_⟩
  · intro n m
    change inner ℂ (coordinateMap S (ket n)) (coordinateMap S (ket m)) = _
    rw [coordinateMap_inner]
    simp [ket, Finsupp.single_apply, eq_comm]
  · rw [norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    change Real.sqrt (Complex.re (inner ℂ (coordinateMap S (ket 0))
      (coordinateMap S (ket 0)))) = 1
    rw [coordinateMap_inner]
    simp [ket, Finsupp.sum_single_index]
  · let creation : K → Module.End ℂ D := fun k => Finsupp.linearCombination ℂ
      (fun n => (Real.sqrt ((n k : ℝ) + 1) : ℂ) • ket (n + e k))
    let annihilation : K → Module.End ℂ D := fun k => Finsupp.linearCombination ℂ
      (fun n => if 0 < n k then (Real.sqrt (n k : ℝ) : ℂ) • ket (n - e k) else 0)
    let number : K → Module.End ℂ D := fun k => (creation k).comp (annihilation k)
    have hc (k : K) (n : S) : creation k (ket n) =
        (Real.sqrt ((n k : ℝ) + 1) : ℂ) • ket (n + e k) := by
      change (Finsupp.linearCombination ℂ _) (Finsupp.single n 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
    have ha (k : K) (n : S) (hn : 0 < n k) : annihilation k (ket n) =
        (Real.sqrt (n k : ℝ) : ℂ) • ket (n - e k) := by
      change (Finsupp.linearCombination ℂ _) (Finsupp.single n 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
      simp only [hn, ↓reduceIte]
    have hz (k : K) (n : S) (hn : n k = 0) : annihilation k (ket n) = 0 := by
      change (Finsupp.linearCombination ℂ _) (Finsupp.single n 1) = _
      rw [Finsupp.linearCombination_single, one_smul]
      simp only [hn, Nat.lt_irrefl, ↓reduceIte]
    refine ⟨(creation, annihilation, number), ⟨hc, ha, hz, fun _ => rfl⟩, ?_⟩
    rintro ⟨c, a, num⟩ ⟨hc', ha', hz', hnum⟩
    have hce : c = creation := by
      funext k
      apply Finsupp.basisSingleOne.ext
      intro n
      simpa only [Finsupp.coe_basisSingleOne] using (hc' k n).trans (hc k n).symm
    have hae : a = annihilation := by
      funext k
      apply Finsupp.basisSingleOne.ext
      intro n
      rcases Nat.eq_zero_or_pos (n k) with hn | hn
      · simpa only [Finsupp.coe_basisSingleOne] using (hz' k n hn).trans (hz k n hn).symm
      · simpa only [Finsupp.coe_basisSingleOne] using (ha' k n hn).trans (ha k n hn).symm
    have hne : num = number := by
      change ∀ k, num k = (c k).comp (a k) at hnum
      funext k
      rw [hnum k, hce, hae]
    exact Prod.ext hce (Prod.ext hae hne)

end MathlibExt.Physics
