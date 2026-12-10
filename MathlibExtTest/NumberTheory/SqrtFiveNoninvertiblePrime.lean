/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.SqrtFiveNoninvertiblePrime

example : (Ideal.span {2, (⟨1, 1⟩ : Zsqrtd 5)}).IsPrime :=
  Zsqrtd.sqrtFive_noninvertible_prime.1

#print axioms Zsqrtd.sqrtFive_noninvertible_prime
