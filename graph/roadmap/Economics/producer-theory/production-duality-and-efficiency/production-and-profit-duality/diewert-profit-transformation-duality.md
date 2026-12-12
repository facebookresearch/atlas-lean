# Diewert profit-transformation function duality

A convex technology written as a transformation function and its profit function carry the same information. Diewert used this duality to build flexible quadratic and generalized Leontief profit functions that correspond to well-behaved multiproduct technologies.

**Setting.** Let $Y\subseteq\mathbb{R}^n$ be a nonempty closed convex production set with free disposal, described by a transformation function $t$ with $Y=\{v:t(v)\le 0\}$, and let $\pi(p)=\sup\{p\cdot v:v\in Y\}$ for $p\in\mathbb{R}^n_{++}$, assumed finite.

**Theorem (Diewert 1973).**

1. $\pi$ is convex, positively linearly homogeneous and continuous on $\mathbb{R}^n_{++}$, and $Y=\{v:p\cdot v\le\pi(p)\ \forall p\in\mathbb{R}^n_{++}\}$, so $\pi$ determines the transformation frontier.
2. Where $\pi$ is differentiable, the profit-maximizing netput is $v(p)=\nabla\pi(p)$, and where it is twice differentiable, $\nabla^2\pi(p)$ is symmetric positive semidefinite with $\nabla^2\pi(p)\,p=0$.
3. Flexible forms such as the normalized quadratic and the generalized Leontief profit function can attain arbitrary admissible value, gradient and Hessian at a point; whenever such a form is convex and linearly homogeneous on $\mathbb{R}^n_{++}$, it is the profit function of a closed convex free-disposal technology given by the formula in (1).

## Expansion

- Part (1) restricts the support-function duality of convex sets to strictly positive prices, using free disposal for recovery.
- Part (2) is Hotelling's lemma plus Euler's theorem applied to the degree-zero homogeneous gradient of the degree-one homogeneous profit function.
- Part (3) solves the linear matching equations for the coefficients and invokes (1) for the dual technology.

## Depends on

- [McFadden profit function duality](mcfadden-profit-function-duality.md)

## Proof depends on

- [McFadden profit function duality](mcfadden-profit-function-duality.md)

## Sources

- Diewert (1973), Functional forms for profit and transformation functions, Journal of Economic Theory 6(3), 284-316: [doi:10.1016/0022-0531(73)90051-3](https://doi.org/10.1016/0022-0531(73)90051-3)
