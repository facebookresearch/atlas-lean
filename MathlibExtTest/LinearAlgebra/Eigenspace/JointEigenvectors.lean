/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.Eigenspace.JointEigenvectors

open MetaMathlibExt

-- A joint eigenvector in the span of joint eigenvectors has one of their eigenvalue systems.
#check @JointEigenvectors.exists_eq_of_sum
