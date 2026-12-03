/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Control.ExponentialPolynomialIntegrability

/-! # Compatibility import for the proved exponential-polynomial criteria -/

namespace WantedExt.Analysis.ExponentialPolynomialIntegrabilityWanted

open MathlibExt.Analysis.Control

@[deprecated (since := "2026-12-03")]
public alias exponential_polynomial_integrability_criteria :=
  ExponentialPolynomialIntegrability.exponential_polynomial_integrability_criteria

end WantedExt.Analysis.ExponentialPolynomialIntegrabilityWanted
