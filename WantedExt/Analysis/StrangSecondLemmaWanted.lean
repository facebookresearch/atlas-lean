/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import MathlibExt.Analysis.InnerProductSpace.StrangLemma

namespace MathlibExt.Analysis.InnerProductSpace.StrangLemma

/-- **Strang's second lemma for nonconforming finite element methods.** Let `V`
be a real Hilbert space, let `Vh` be a finite-dimensional space not necessarily
contained in `V`, and let `H` be the sum space `V(h) = V + Vh` carrying the
mesh-dependent norm as its norm. `JV` is the injective linear embedding of `V`
into `H` and `Jh` is the isometric embedding of `Vh` into `H`; the
mesh-dependent norm on `H` need not agree with the Hilbert-space norm of `V`.
Let `ah : H →L[ℝ] H →L[ℝ] ℝ` be bounded on `H` with constant `M > 0` and
uniformly coercive on `Vh` with constant `α > 0`, and let `uh ∈ Vh` solve the
discrete problem `ah (Jh uh) (Jh vh) = Fh vh` for all `vh ∈ Vh`. Then the
error, measured in the mesh-dependent norm, is bounded by the
best-approximation error plus the nonconforming consistency error:
`‖JV u - Jh uh‖ ≤ (1 + M / α) * ⨅ vh, ‖JV u - Jh vh‖ + (1 / α) * ⨆ wh ≠ 0, ‖ah (JV u) (Jh wh) - Fh
wh‖ / ‖Jh wh‖`.

See S. C. Brenner and L. R. Scott, *The Mathematical Theory of Finite Element
Methods*, 3rd ed., (10.1.1) Lemma, p. 272, which states this estimate when `H`
is a Hilbert space containing `V` and `Vh`; the statement here generalises it to
a normed space `H`. See also P. G. Ciarlet, *The Finite Element Method for
Elliptic Problems*, Theorem 4.2.2. -/
theorem_wanted strang_second_lemma
    {V Vh H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup Vh] [NormedSpace ℝ Vh] [FiniteDimensional ℝ Vh]
    [NormedAddCommGroup H] [NormedSpace ℝ H]
    (JV : V →ₗ[ℝ] H) (hJV : Function.Injective JV) (Jh : Vh →ₗᵢ[ℝ] H)
    (ah : H →L[ℝ] H →L[ℝ] ℝ) (Fh : Vh →L[ℝ] ℝ)
    {M α : ℝ} (hM : 0 < M) (hα : 0 < α)
    (hbound : ∀ v w, ‖ah v w‖ ≤ M * ‖v‖ * ‖w‖)
    (hco : ∀ vh : Vh, α * ‖Jh vh‖ * ‖Jh vh‖ ≤ ah (Jh vh) (Jh vh))
    {u : V} {uh : Vh} (huh : ∀ vh, ah (Jh uh) (Jh vh) = Fh vh) :
    ‖JV u - Jh uh‖ ≤ (1 + M / α) * (⨅ vh : Vh, ‖JV u - Jh vh‖)
      + (1 / α) * ⨆ (wh : Vh) (_ : wh ≠ 0), ‖ah (JV u) (Jh wh) - Fh wh‖ / ‖Jh wh‖

end MathlibExt.Analysis.InnerProductSpace.StrangLemma
