# Ensemble optimal control of drug dosing in a multi-clone tumour model

This overview links the components of the mathematical model and the separate
results about its averaged cost. It describes an ensemble of model trajectories,
not a clinical dosing protocol.

## Model and objective

- The [multi-clone parameters](../../params-4.md), [admissibility conditions](../../is-admissible-4.md),
  [continuous parameter family](../../is-continuous-family.md), and [switching matrices](../../is-switching-matrix.md)
  specify the uncertain model. The [total burden](../../total-2.md) is the sum
  of the clone sizes. The [initial state](../../initial-state.md) and
  [state set](../../state-set.md) specify the data and the nonnegative,
  carrying-capacity-bounded region.
- The [drift](../../drift-2.md) and [dose coefficient](../../control-field.md)
  give the [control-affine vector field](../../field-2.md); the
  [component formula](../../field-apply.md) spells out each clone equation.
  The [total-size equation](../../total-field.md) records how the switching
  terms cancel.
- The [admissible doses](../../admissible-doses.md),
  [Carathéodory solution condition](../../is-solution.md), and [trajectory](../../trajectory.md)
  specify the controlled trajectories. The [ensemble cost](../../ensemble-cost.md)
  averages the integrated burden penalty over the parameter measure.

## Results

- **Invariance:** [a solution stays in the state set](../../maps-to-state-set.md),
  with [the initial state admissible](../../initial-state-mem-state-set.md)
  and [the selected trajectory in the state set](../../trajectory-mem-state-set.md)
  under the hypotheses stated on those pages.
- **Existence and stability:** [existence of an ensemble-optimal dose](../../exists-is-min-on-ensemble-cost.md)
  and [convergence of optimal values and weak limit minimisers](../../tendsto-ensemble-cost-of-tendsto.md)
  under weak convergence of the parameter measures. The latter uses
  [weak square-integrable convergence of doses](../../weak-l2-tendsto.md).
- **Derivative and projection:** the [adjoint right-hand side](../../adjoint-rhs-2.md),
  [backward adjoint condition](../../is-adjoint-2.md), and [switching function](../../switching-function.md)
  enter the [ensemble derivative statement](../../has-deriv-at-ensemble-cost.md).
  The [projected step identity](../../proj-doses-sub-ae-eq.md) uses the
  [scalar box projection](../../clip.md), [scalar tangent projection](../../tangent-proj.md),
  their pointwise lifts [to doses](../../proj-doses.md) and
  [to directions](../../proj-tangent.md).
  The nearest-point results are separate: [dose projection](../../e-lp-norm-sub-proj-doses-le.md)
  and [projection onto the sign cone](../../e-lp-norm-sub-proj-tangent-le.md)
  ([sign cone](../../sign-cone.md)).
- **Bang-bang condition:** see the [ensemble pointwise minimum statement](../../ae-minimum-of-is-min-on-ensemble-cost.md)
  and [the implication from the directional derivative](../../ae-minimum-of-is-min-on.md).
  The [scalar linear minimization result](../../bang-bang-of-minimum.md) gives
  the two endpoint choices. These use **minimization** with $\psi=\nabla\mathcal J$
  as on the [ensemble derivative statement](../../has-deriv-at-ensemble-cost.md)
  (the source's Eq. (2.23)); arXiv v3 Remark 4, Eq. (2.10), prints the opposite
  optimization sign.

## Remarks

The source's claims beyond the statements linked above:

> “the sequence of functionals $(J_k)_{k\ge 1}$ is $\Gamma$-convergent to the functional $J$ with respect to the $L^2$-weak topology”
>
> — arXiv v3, §2, proof of Theorem 2.2, p. 9. The linked convergence statement concerns optimal values and weak limit points of minimisers.

> “In the case we approximate $\mu$ with a discrete measure $\mu_k$ with finite support, Theorem 2.2 ensures that any minimizer of $J_k$ is a good competitor as well for the original objective functional $J$.”
>
> — arXiv v3, §2, Remark 3, p. 9.

> “If the set $\{t\in[0,T]:\psi(t)=0\}$ has positive Lebesgue measure, the control $D^\star$ is said to be a singular arc.”
>
> — arXiv v3, §2, Remark 4, p. 10.

> “On the one hand, the linear penalization led to outcomes substantially identical to MTD. On the other hand, the hyperbolic cost introduced in eq. (3.11) showed promising results.”
>
> — arXiv v3, §3.3, “Ensemble optimal control: conclusions”, p. 26. MTD means maximum tolerated dose.

> “However, when $\ell$ has a hyperbolic profile, the computed policy suggests a delayed starting of the therapy, and on average it outperforms MTD and AT in terms of ‘time to progression’ (see Tables 4 and 6).”
>
> — arXiv v3, Introduction, p. 5, referring to Tables 4 and 6. AT means adaptive therapy. This is a comparison in the paper's simulations, not a clinical recommendation or a general guarantee.

## Sources

- A. Scagliotti, F. Scagliotti, L. D. Locati, and F. Sottotetti, “Ensemble Optimal Control for Managing Drug Resistance in Cancer Therapies”, *Bulletin of Mathematical Biology* 88 (2026), 92, <https://doi.org/10.1007/s11538-026-01661-z>.
- The authors' [arXiv:2503.08927v3](https://arxiv.org/abs/2503.08927v3): §1, p. 5; §2, Eqs. (2.1)–(2.8), Lemma 2.1, Theorem 2.2, Remarks 3–4, Proposition 2.5, Corollary 2.6, Lemma 2.7, and Proposition 2.8; §3.3 for the simulation discussion.
