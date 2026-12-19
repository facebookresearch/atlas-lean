# Saari-Simon effective price mechanisms

A price adjustment rule that makes every regular equilibrium of every economy locally stable must use essentially all entries of the excess demand Jacobian; tatonnement-type rules cannot work universally.

**Setting.** Let $n=\ell-1\ge 1$ and use reduced excess demand $f$ in numeraire coordinates. A mechanism is a $C^1$ map $\Phi(w,J)$, defined for $w\in\mathbb{R}^n$ and nonsingular $J\in\mathbb{R}^{n\times n}$, with $\Phi(0,J)=0$, inducing $\dot q=\Phi(f(q),Df(q))$. It is locally effective if for every smooth economy and every regular equilibrium $q^*$ the linearization

$$
A(J)\,J,\qquad A(J)=D_w\Phi(0,J),\quad J=Df(q^*),
$$

has all eigenvalues with negative real part.

**Theorem (Saari and Simon 1978).** If $\Phi$ is locally effective, then for every pair $(i,j)$ the matrix $A(J)$ depends nontrivially on the entry $J_{ij}$; in particular no mechanism using only $f$, or ignoring any entry of $Df$, is locally effective.

## Depends on

- [Global Newton price flow](global-newton-price-flow.md)

## Proof depends on

- [Geanakoplos-Polemarchakis disaggregation of excess demand](gp-disaggregation-excess-demand.md)

## Expansion

- By local disaggregation every nonsingular $J$ is the reduced Jacobian at a regular equilibrium of some economy.
- Stability of $A(J)J$ forces $\mathrm{sgn}\det A(J)\cdot\mathrm{sgn}\det J=(-1)^n$ for every nonsingular $J$.
- If $A$ ignored $J_{ij}$, pick $J$ with nonzero cofactor at $(i,j)$ and move $J_{ij}$ across the value where $\det J=0$: $\det J$ changes sign while $A(J)$ does not, a contradiction.

## Sources

- [Saari, D. G. and Simon, C. P. (1978). Effective Price Mechanisms. Econometrica 46, 1097-1125.](https://doi.org/10.2307/1911438)
