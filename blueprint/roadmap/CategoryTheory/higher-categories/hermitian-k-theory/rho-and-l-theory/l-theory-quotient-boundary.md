# The boundary in a Poincaré–Verdier L-sequence

Let $(\mathcal C,Q)\to(\mathcal D,\Phi)\to(\mathcal E,\Psi)$ be a Poincaré–Verdier sequence and let $i\in\mathbb Z$. The connecting map $L_i(\mathcal E,\Psi)\to L_{i-1}(\mathcal C,Q)$ sends the class represented by $(X,q)\in\operatorname{Pn}(\mathcal E,\Psi[-i])$ to the class of $\partial(Y,q')\in\operatorname{Pn}(\mathcal C,Q[1-i])$ for any hermitian lift $(Y,q')\in\operatorname{Fm}(\mathcal D,\Phi[-i])$. Such a lift exists and the class of its boundary is independent of the lift.

## Proof sketch

Shift to $i=1$. The representative $X$ defines the loop $0\leftarrow X\to 0$ in the $\rho$-space via the inverse boundary isomorphism of CDH II, Proposition 3.1.11. Lemma 4.4.3 with empty parameter space lifts its form to $(Y,q')$. Surgery for the zero-target datum $Y\to 0$ produces a cobordism from zero to $\partial(Y,q')$. Its image under the quotient is the chosen loop, so its endpoint represents the connecting class by path lifting in the $\rho$ Kan fibration.

## Depends on

- [The Poincaré boundary of a hermitian form](boundary-of-a-hermitian-form.md)
- [The L-theory spectrum of a Poincare category](../l-theory-spectrum.md)

## Proof depends on

- [Lifting compact hermitian data across a quotient](compact-hermitian-quotient-lift.md)
- [Rho form spaces satisfy Verdier localization](rho-kan-verdier-localization.md)
- [Shift delooping of a bordism-invariant functor](../hyperbolic-norm-and-bordification/bordism-invariant-shift-delooping.md)
- [The rho L-theory space](rho-l-theory-space.md)

## Expansion

1. At degree one identify the shifted class with a loop represented by the zero-ended rho diagram. Lift its form using the empty-parameter case, apply zero-target surgery and identify the endpoint of the lifted path. Shift the quadratic structure for arbitrary integral degree.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Proposition 4.4.8 with full proof, pp. 105–106.
