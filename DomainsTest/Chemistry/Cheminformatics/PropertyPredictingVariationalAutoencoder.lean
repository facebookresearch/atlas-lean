/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Chemistry.Cheminformatics.PropertyPredictingVariationalAutoencoder

open MeasureTheory
open scoped ENNReal NNReal

namespace DomainsTest.Chemistry.Cheminformatics.PropertyPredictingVAE

open Domains.Chemistry.Cheminformatics.PropertyPredictingVAE

variable {A : Type*} [Finite A] {d p : ℕ}
variable (m : Model A d p) (x : List A) (label : Fin p → ℝ)

-- The KL divergence is zero when the encoder law agrees with the prior.
example (h : (m.encoder x).law = m.prior.law) : m.divergence x = 0 := by
  simp [Model.divergence, h]

-- For two probability laws the divergence is exactly the log-ratio expectation.
example : m.divergence x =
    ∫ z, llr (m.encoder x).law m.prior.law z ∂((m.encoder x).law) := by
  exact InformationTheory.toReal_klDiv_of_measure_eq
    (m.encoder_absolutelyContinuous x) (by simp)

-- The model assumptions rule out infinite divergence before converting to a real number.
example : InformationTheory.klDiv (m.encoder x).law m.prior.law ≠ ∞ :=
  InformationTheory.klDiv_ne_top (m.encoder_absolutelyContinuous x)
    (m.integrable_log_density_ratio x)

-- Full divergence weight and zero property weight give the negative variational term.
example : m.stageLoss 1 0 (x, label) = -m.elbo x := by
  simp [Model.stageLoss, Model.elbo, sub_eq_add_neg, add_comm]

-- With divergence and regression contributions both switched off, only reconstruction remains.
example : m.stageLoss 0 0 (x, label) = -m.reconstruction x := by
  simp [Model.stageLoss]

-- The divergence and property weights multiply distinct terms; the label is not the code.
example : m.stageLoss 0 1 (x, label) =
    -m.reconstruction x + (m.regressionLoss (m.predictor (m.code x)) label : ℝ) := by
  simp [Model.stageLoss]

example [MeasurableSpace (List A)] (s : LossStage m)
    (hβ : s.divergenceWeight = 1) (hγ : s.propertyWeight = 0) :
    s.objective = ∫ xy : List A × (Fin p → ℝ), -(m.elbo xy.1) ∂s.law := by
  unfold LossStage.objective
  congr 1
  funext xy
  simp [Model.stageLoss, Model.elbo, hβ, hγ, sub_eq_add_neg, add_comm]

end DomainsTest.Chemistry.Cheminformatics.PropertyPredictingVAE
