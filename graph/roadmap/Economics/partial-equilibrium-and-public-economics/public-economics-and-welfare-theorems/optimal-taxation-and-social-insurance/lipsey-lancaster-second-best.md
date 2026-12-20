# Lipsey-Lancaster general theory of second best

If one Paretian marginal condition is blocked by an extra constraint, the constrained optimum generally violates every other Paretian condition as well, and satisfying more of them need not raise welfare.

**Setting.** Let $F,\Phi:\mathbb R^n\to\mathbb R$, $n\ge3$, be twice continuously differentiable. The first-best problem maximizes $F(x)$ subject to $\Phi(x)=0$; at an interior optimum with $F_n,\Phi_n\ne0$ the Paretian conditions are $F_i/F_n=\Phi_i/\Phi_n$ for $i=1,\dots,n-1$. Fix $k\ne1$ and add the constraint $Q(x)=0$, where

$$
Q(x)=\frac{F_1(x)}{F_n(x)}-k\,\frac{\Phi_1(x)}{\Phi_n(x)},
$$

defined where $F_n,\Phi_n\ne0$.

**Theorem (Lipsey and Lancaster 1956).** Let $x^*$ be a local maximizer of $F$ subject to $\Phi=0$ and $Q=0$ at which $F_n,\Phi_n,\Phi_1\ne0$ and $\nabla\Phi(x^*)$, $\nabla Q(x^*)$ are linearly independent.

1. There are multipliers $\mu,\theta$ with $\theta\ne0$ such that $\nabla F=\mu\nabla\Phi+\theta\nabla Q$ at $x^*$.
2. For each $i\in\{2,\dots,n-1\}$, the Paretian condition $F_i/F_n=\Phi_i/\Phi_n$ holds at $x^*$ if and only if

    $$
    \mu\,\Phi_n\ne-\theta Q_n\quad\text{and}\quad Q_i\,\Phi_n=Q_n\,\Phi_i\quad\text{at }x^*.
    $$

3. There exist such $F$, $\Phi$, $k$ and two points satisfying both constraints, the second fulfilling strictly more of the remaining Paretian conditions than the first, at which $F$ is strictly lower.

## Expansion

- Apply the Lagrange multiplier rule under the stated linear-independence qualification.
- Show $\theta\ne0$: if $\theta=0$ then $F_1/F_n=\Phi_1/\Phi_n$, contradicting $Q=0$ with $k\ne1$ and $\Phi_1\ne0$.
- Divide the $i$-th and $n$-th multiplier equations and cross-multiply to obtain the criterion in item 2.
- Exhibit a three-good quadratic example for item 3.

## Depends on

None.

## Proof depends on

None.

## Sources

- Lipsey and Lancaster (1956), The general theory of second best, Review of Economic Studies: [doi:10.2307/2296233](https://doi.org/10.2307/2296233)
