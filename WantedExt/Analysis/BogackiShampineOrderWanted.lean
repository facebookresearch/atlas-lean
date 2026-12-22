/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# The Bogacki–Shampine pair has orders 2 and 3
-/
module

public import MathlibExt.Analysis.ODE.EmbeddedRungeKuttaOrder
public import Batteries.Util.ProofWanted

@[expose] public section

namespace MathlibExt.Analysis.ODE.RungeKutta

/-- **The Bogacki–Shampine pair has orders 2 and 3.** The Bogacki–Shampine pair, with four
stages, is an embedded Runge–Kutta pair of orders $2$ and $3$: its method with weights
$(\frac{7}{24}, \frac14, \frac13, \frac18)$ has local error $O(h^3)$ and its method with
weights $(\frac29, \frac13, \frac49, 0)$ has local error $O(h^4)$, along solutions of every
smooth vector field on a finite-dimensional real normed space.

The proved `bogackiShampine_order_conditions` gives the algebraic order-two and order-three
conditions of the two weight vectors; what remains is their consequence for the local error.

Source: T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition,
https://fncbook.com/adaptive-rk, Section 6.5.2, (6.5.5). -/
theorem_wanted bogackiShampine_isEmbeddedPair : IsEmbeddedPair bogackiShampine 2

end MathlibExt.Analysis.ODE.RungeKutta
