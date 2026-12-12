/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.ChannelSymmetryAveraging

open InformationTheory

-- The trivial group action gives no gain and imposes no symmetry on the binary channel.
example (W : Bool → Bool → ℝ) (hw : ∀ x y, 0 ≤ W x y) (wn : ∀ x, ∑ y, W x y = 1)
    (p : Bool → ℝ) (hp : ∀ x, 0 ≤ p x) (pn : ∑ x, p x = 1) :=
  channel_symmetry_averaging (G := Unit) W (by simp) hw wn p hp pn
