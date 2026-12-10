/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Complexity.SplitCoordinateInformation

open MathlibExt.Computability.CommunicationComplexity Finset
open scoped BigOperators

open InformationTheory

example {Ω : Type*} [Finite Ω] (p : PMF Ω) (a b c d m : Ω → Bool)
    (h : p.map (fun x => ((a x,b x),(c x,d x))) =
      prodJoint (p.map (fun x => (a x,b x))) (p.map (fun x => (c x,d x)))) :
    finiteConditionalMutualInformation (p.map fun x => (a x,m x,b x,d x)) +
      finiteConditionalMutualInformation (p.map fun x => (c x,m x,a x,d x)) ≤
      finiteConditionalMutualInformation (p.map fun x => ((a x,c x),m x,b x,d x)) :=
  split_coordinate_information p a b c d m h
