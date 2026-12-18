/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.Sequence.KalmanFilter

/-!
# Affine estimation from innovations

For fixed filter matrices, the observation and innovation sequences are related by a causal
change of coordinates with identity diagonal blocks. We prove the two inclusions of estimator
spaces directly, without constructing the block matrices. All identities hold pointwise.
-/

namespace WantedExt.Physics

open Matrix Cslib.MachineLearning.Sequence.KalmanFilter

/-- Affine estimators from a finite observation history, with arbitrary matrix coefficients.
The output index instances are retained for compatibility with the finite-dimensional filtering
interface; only the input indices are summed over in the matrix action. -/
@[expose] public def affineHistorySpace {Ω n p : Type*}
    [_output : Fintype n] [_decOutput : DecidableEq n]
    [Fintype p] [DecidableEq p] {k : ℕ}
    (Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p) : Set (Ω → EuclideanSpace ℝ n) :=
  {Y | ∃ (a : EuclideanSpace ℝ n) (L : Fin (k + 1) → Matrix n p ℝ),
    Y = fun ω => a + ∑ j, toEuclideanLin (L j) (Z j ω)}

variable {Ω n p d : Type*} [Fintype n] [DecidableEq n] [Fintype p] [DecidableEq p]
  [Fintype d] [DecidableEq d] {k : ℕ}
  {Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p}

private lemma constant_mem (a : EuclideanSpace ℝ n) : (fun _ => a) ∈ affineHistorySpace Z := by
  refine ⟨a, 0, ?_⟩
  funext ω
  simp

private lemma entry_mem (Z : Fin (k + 1) → Ω → EuclideanSpace ℝ p) (i : Fin (k + 1)) :
    Z i ∈ affineHistorySpace Z := by
  refine ⟨0, fun j => toEuclideanLin.symm (if j = i then LinearMap.id else 0), ?_⟩
  funext ω
  rw [zero_add, Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

private lemma add_mem {x y : Ω → EuclideanSpace ℝ n}
    (hx : x ∈ affineHistorySpace Z) (hy : y ∈ affineHistorySpace Z) :
    (fun ω => x ω + y ω) ∈ affineHistorySpace Z := by
  obtain ⟨a, A, rfl⟩ := hx
  obtain ⟨b, B, rfl⟩ := hy
  refine ⟨a + b, A + B, ?_⟩
  funext ω
  simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  exact add_add_add_comm _ _ _ _

private lemma sub_mem {x y : Ω → EuclideanSpace ℝ n}
    (hx : x ∈ affineHistorySpace Z) (hy : y ∈ affineHistorySpace Z) :
    (fun ω => x ω - y ω) ∈ affineHistorySpace Z := by
  obtain ⟨a, A, rfl⟩ := hx
  obtain ⟨b, B, rfl⟩ := hy
  refine ⟨a - b, A - B, ?_⟩
  funext ω
  simp only [Pi.sub_apply, map_sub, LinearMap.sub_apply, Finset.sum_sub_distrib]
  abel

private lemma image_mem (M : Matrix d n ℝ) {x : Ω → EuclideanSpace ℝ n}
    (hx : x ∈ affineHistorySpace Z) :
    (fun ω => toEuclideanLin M (x ω)) ∈ affineHistorySpace Z := by
  obtain ⟨a, A, rfl⟩ := hx
  refine ⟨toEuclideanLin M a,
    fun j => toEuclideanLin.symm ((toEuclideanLin M).comp (toEuclideanLin (A j))), ?_⟩
  funext ω
  simp [map_sum]

private lemma history_subset {Y : Fin (k + 1) → Ω → EuclideanSpace ℝ p}
    (h : ∀ i, Y i ∈ affineHistorySpace Z) :
    affineHistorySpace (n := d) Y ⊆ affineHistorySpace Z := by
  rintro _ ⟨a, L, rfl⟩
  apply add_mem (constant_mem a)
  have sum_eq : (fun ω => ∑ j, toEuclideanLin (L j) (Y j ω)) =
      ∑ j, (fun ω => toEuclideanLin (L j) (Y j ω)) := by
    funext ω
    rw [Finset.sum_apply]
  rw [sum_eq]
  exact Finset.sum_induction (fun j ω => toEuclideanLin (L j) (Y j ω))
    (fun x => x ∈ affineHistorySpace Z) (fun _ _ => add_mem) (constant_mem 0)
    (fun j _ => image_mem (L j) (h j))

variable {r : Type*} [Fintype r]

/-- For any initial belief and deterministic matrices, the innovations of the Kalman recursion
through time `k` give exactly the affine estimators available from the observations, for any
finite output dimension. The filtered mean lies in both spaces. This is a pointwise result
for arbitrary histories: no probability law, covariance positivity or invertibility is required.
It uses the same gain convention at singular matrices as `filteredBelief`. -/
public theorem kalman_affine_history (F : ℕ → Matrix n n ℝ) (G : ℕ → Matrix n r ℝ)
    (Q : ℕ → Matrix r r ℝ) (H : ℕ → Matrix p n ℝ) (R : ℕ → Matrix p p ℝ)
    (b : Belief n) (z : ℕ → Ω → EuclideanSpace ℝ p) (k : ℕ) :
    let prior := fun (j : ℕ) (ω : Ω) =>
      predictedBelief F G Q (fun i => (H i)ᵀ) R b j (fun i => z i ω)
    let innovation := fun (j : ℕ) (ω : Ω) => z j ω - toEuclideanLin (H j) (prior j ω).mean
    let estimate := fun ω =>
      (filteredBelief F G Q (fun i => (H i)ᵀ) R b k (fun i => z i ω)).mean
    (affineHistorySpace (n := d) (fun j : Fin (k + 1) => innovation j) =
      affineHistorySpace (n := d) (fun j : Fin (k + 1) => z j)) ∧
    estimate ∈ affineHistorySpace (fun j : Fin (k + 1) => z j) ∧
    estimate ∈ affineHistorySpace (fun j : Fin (k + 1) => innovation j) := by
  intro prior innovation estimate
  let obs := fun j : Fin (k + 1) => z j
  let err := fun j : Fin (k + 1) => innovation j
  let post := fun (j : ℕ) (ω : Ω) =>
    filteredBelief F G Q (fun i => (H i)ᵀ) R b j (fun i => z i ω)
  let ref := fun j => predictedBelief F G Q (fun i => (H i)ᵀ) R b j 0
  have step (j : ℕ) (ω : Ω) : post j ω = update (H j) (R j) (z j ω) (prior j ω) := by
    simp only [post, filteredBelief, transpose_transpose, prior]
    rfl
  have next_prior (j : ℕ) (ω : Ω) :
      prior (j + 1) ω = predict (F j) (G j * Q j * (G j)ᵀ) (post j ω) := by
    rw [step]
    simp only [prior, predictedBelief, transpose_transpose]
    rfl
  -- Carry the deterministic covariance together with the two representations of the mean.
  have history (j : ℕ) (hj : j ≤ k) :
      (∀ ω, (prior j ω).cov = (ref j).cov) ∧
      (fun ω => (prior j ω).mean) ∈ affineHistorySpace obs ∧
      (fun ω => (prior j ω).mean) ∈ affineHistorySpace err ∧
      innovation j ∈ affineHistorySpace obs ∧ z j ∈ affineHistorySpace err ∧
      (fun ω => (post j ω).mean) ∈ affineHistorySpace obs ∧
      (fun ω => (post j ω).mean) ∈ affineHistorySpace err := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      have prior_data : (∀ ω, (prior j ω).cov = (ref j).cov) ∧
          (fun ω => (prior j ω).mean) ∈ affineHistorySpace obs ∧
          (fun ω => (prior j ω).mean) ∈ affineHistorySpace err := by
        cases j with
        | zero => exact ⟨fun _ => rfl, constant_mem b.mean, constant_mem b.mean⟩
        | succ i =>
          obtain ⟨hc, _, _, _, _, ho, he⟩ := ih i (Nat.lt_succ_self i) (Nat.le_of_succ_le hj)
          refine ⟨?_, ?_, ?_⟩
          · intro ω
            rw [next_prior, step]
            have hz : Fin.init (0 : Fin (i + 1) → EuclideanSpace ℝ p) = 0 := rfl
            simp only [ref, predictedBelief, hz, transpose_transpose, predict, update, gain, hc]
          · simp only [next_prior, predict]
            exact image_mem (F i) ho
          · simp only [next_prior, predict]
            exact image_mem (F i) he
      obtain ⟨hc, ho, he⟩ := prior_data
      let idx : Fin (k + 1) := ⟨j, Nat.lt_succ_of_le hj⟩
      have io : innovation j ∈ affineHistorySpace obs :=
        sub_mem (entry_mem obs idx) (image_mem (H j) ho)
      have ze : z j ∈ affineHistorySpace err := by
        have hz : z j = fun ω => innovation j ω + toEuclideanLin (H j) (prior j ω).mean := by
          funext ω
          exact (sub_add_cancel _ _).symm
        rw [hz]
        exact add_mem (entry_mem err idx) (image_mem (H j) he)
      let K := gain (H j) (R j) (ref j)
      have repr : (fun ω => (post j ω).mean) =
          fun ω => (prior j ω).mean + toEuclideanLin K (innovation j ω) := by
        funext ω
        rw [step]
        simp only [update, K, gain, hc, innovation]
      refine ⟨hc, ho, he, io, ze, ?_⟩
      rw [repr]
      exact ⟨add_mem ho (image_mem K io), add_mem he (image_mem K (entry_mem err idx))⟩
  exact ⟨Set.Subset.antisymm
    (history_subset fun i => (history i (Nat.le_of_lt_succ i.isLt)).2.2.2.1)
    (history_subset fun i => (history i (Nat.le_of_lt_succ i.isLt)).2.2.2.2.1),
    (history k le_rfl).2.2.2.2.2⟩

end WantedExt.Physics
