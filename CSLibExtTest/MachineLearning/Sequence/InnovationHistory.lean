/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.MachineLearning.Sequence.InnovationHistory

/-! # Tests of the change between observation and innovation histories -/

open Matrix Cslib.MachineLearning.Sequence.KalmanFilter WantedExt.Physics

variable {Ω : Type*} (b : Belief (Fin 2)) (z : ℕ → Ω → EuclideanSpace ℝ (Fin 3))
  (F : ℕ → Matrix (Fin 2) (Fin 2) ℝ) (G : ℕ → Matrix (Fin 2) (Fin 1) ℝ)
  (Q : ℕ → Matrix (Fin 1) (Fin 1) ℝ) (H : ℕ → Matrix (Fin 3) (Fin 2) ℝ)
  (R : ℕ → Matrix (Fin 3) (Fin 3) ℝ)

-- At time zero this is translation by the projected initial mean, not a linear span.
example (A : Matrix (Fin 3) (Fin 2) ℝ) :
    affineHistorySpace (n := Fin 4) (fun _ : Fin 1 => fun ω => z 0 ω - toEuclideanLin A b.mean) =
      affineHistorySpace (n := Fin 4) (fun _ : Fin 1 => z 0) := by
  have h := (kalman_affine_history (d := Fin 4) (r := Fin 1) 0 0 0 (fun _ => A) 0 b z 0).1
  have base (j : Fin 1) (ω : Ω) :
      predictedBelief (r := Fin 1) 0 0 0 (fun _ => Aᵀ) 0 b j (fun i => z i ω) = b := by
    rw [Subsingleton.elim j 0]
    rfl
  simpa only [base, Fin.val_eq_zero] using h

-- Both observation and noise matrices vanish, so the innovation covariance is singular.
example : (fun ω => (filteredBelief F G Q (p := Fin 3) 0 0 b 1 (fun j => z j ω)).mean) ∈
    affineHistorySpace (fun j : Fin 2 => z j) := by
  have hz : (fun _ : ℕ => (0 : Matrix (Fin 3) (Fin 2) ℝ)ᵀ) = 0 := by
    funext i
    simp
  simpa only [Pi.zero_apply, hz] using (kalman_affine_history (d := Fin 2) F G Q 0 0 b z 1).2.1

-- A readout of the second observation can be recovered from the first two innovations.
example (A : Matrix (Fin 4) (Fin 3) ℝ) (a : EuclideanSpace ℝ (Fin 4)) :
    let e := fun (j : ℕ) (ω : Ω) => z j ω - toEuclideanLin (H j)
      (predictedBelief F G Q (fun i => (H i)ᵀ) R b j (fun i => z i ω)).mean
    (fun ω => a + toEuclideanLin A (z 1 ω)) ∈ affineHistorySpace (fun j : Fin 2 => e j) := by
  intro e
  rw [(kalman_affine_history (d := Fin 4) F G Q H R b z 1).1]
  refine ⟨a, fun j => if j = 1 then A else 0, ?_⟩
  funext ω
  simp [Fin.sum_univ_succ]

-- The mean itself is obtainable from innovations for an arbitrary horizon.
example (k : ℕ) :
    let e := fun (j : ℕ) (ω : Ω) => z j ω - toEuclideanLin (H j)
      (predictedBelief F G Q (fun i => (H i)ᵀ) R b j (fun i => z i ω)).mean
    (fun ω => (filteredBelief F G Q (fun i => (H i)ᵀ) R b k (fun i => z i ω)).mean) ∈
      affineHistorySpace (fun j : Fin (k + 1) => e j) :=
  (kalman_affine_history (d := Fin 0) F G Q H R b z k).2.2
