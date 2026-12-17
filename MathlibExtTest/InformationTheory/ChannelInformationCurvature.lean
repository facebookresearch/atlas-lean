/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ChannelInformationCurvature

open InformationTheory

-- Unobserved randomization of a binary-input channel cannot beat the average row-wise choice.
example (w p : PMF Bool) (V : Bool → Bool → PMF Bool) :
    finiteMutualInformation (p.bind fun x => (w.bind fun i => V i x).map (Prod.mk x)) ≤
      ∑ i, (w i).toReal * finiteMutualInformation (p.bind fun x => (V i x).map (Prod.mk x)) :=
  (channel_information_curvature w p (fun _ => p) (V true) V).2
