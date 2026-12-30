# Price response at fixed productivity above the cutoff

Fix an origin $i$ and a destination $j$. Let $t$ be a real shock parameter in an open interval about $0$. Write $c(t)=c_{ij}(t)$ for the cost factor and $s(t)=z^*_{ij}(t)$ for the productivity cutoff. Assume that both functions are positive and differentiable at $0$. Fix a productivity $z>s(0)$, independent of $t$.

Let $v(t)=z/s(t)$ and $v_0=v(0)$. Suppose the markup function $\mu:(1,\infty)\to(0,\infty)$ is differentiable at $v_0$. For $v(t)>1$ use the price rule

$$
p(t)=\frac{c(t)}{z}\mu(v(t)).
$$

Define the markup elasticity at $v_0$ by $\rho(v_0)=v_0\mu'(v_0)/\mu(v_0)$. Then the price is defined in a neighborhood of $0$, and its logarithm has derivative

$$
\left.\frac{d}{dt}\ln p(t)\right|_{t=0}
=\frac{c'(0)}{c(0)}-\rho(v_0)\frac{s'(0)}{s(0)}.
$$

This statement concerns a firm strictly above the cutoff. It gives no derivative at $z=s(0)$ and does not differentiate an integral over firms.

## Depends on

- [Monopolistic competition trade model with variable markups and a choke price](variable-markup-trade-model.md) for the relative efficiency and markup convention.
- [Aggregate trade flows, profits and entry with variable markups](aggregate-trade-flows-profits-and-entry.md) for the meanings of $c_{ij}$ and $z^*_{ij}$.
- [Real logarithm](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md).

## Proof depends on

- [Chain rule for the logarithmic derivative of a composition](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/logarithmic-derivative-of-a-composition.md) for the markup along the shock.
- [Derivative of the logarithm of absolute value on each half-line](../../../Analysis/ordinary-differential-equations/stability-and-bifurcation/lyapunov-s-direct-method/invariant-regions/planar-first-integrals-by-integrating-factors/derivative-of-log-abs-on-half-lines.md) on the positive half-line.
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md) for real factors.
- [A function with a derivative at a point is continuous there](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md) for the strict cutoff inequality near zero.
- [Chain rule for derivatives of functions of one variable over normed fields](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/chain-rule-holomorphic.md) for the logarithm of the positive price.
- The reciprocal rule at a nonzero real value (`HasDerivAt.inv`).
- [A uniform margin above a changing productivity cutoff](a-uniform-margin-above-a-changing-productivity-cutoff.md) with $z_*=z$ keeps the argument of $\mu$ in its open domain.

## Expansion

Check the cutoff convention in the pricing rule. Use the strict margin for the fixed productivity before composing with the markup. Differentiate $v(t)=z/s(t)$ with $z$ constant, then take the logarithmic derivative of the positive price on that neighbourhood.

## Sources

- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [HasDerivAt.inv](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/Deriv/Inv.lean#L112-L115 "HasDerivAt.inv") for the reciprocal rule.

- C. Arkolakis, A. Costinot, D. Donaldson and A. Rodríguez-Clare, *The Elusive Pro-Competitive Effects of Trade*, authors' version dated July 2017: Section 3.2, pricing rule (14) (not read; unverified).
- The price rule is an assumption. Its local derivative at fixed productivity is derived here.
