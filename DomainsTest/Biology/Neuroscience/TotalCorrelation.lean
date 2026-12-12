/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Neuroscience.TotalCorrelation

open MeasureTheory InformationTheory WantedExt.Biology.TotalCorrelationWanted

#check @totalCorrelation

-- A one-neuron population with Boolean responses and a point-mass law: the hypotheses are
-- satisfiable, and the value is the stated divergence.
example :
    (totalCorrelation 1 le_rfl (fun _ => Bool) (Measure.dirac fun _ => true)).1 =
      klDiv (Measure.dirac fun _ : Fin 1 => true)
        (Measure.pi fun i => (Measure.dirac fun _ : Fin 1 => true).map fun y => y i) :=
  (totalCorrelation 1 le_rfl (fun _ => Bool) (Measure.dirac fun _ => true)).2
