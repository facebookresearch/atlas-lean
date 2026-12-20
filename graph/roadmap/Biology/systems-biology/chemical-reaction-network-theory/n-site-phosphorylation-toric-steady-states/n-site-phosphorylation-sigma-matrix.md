# Complex-to-species rate matrix of the n-site phosphorylation system

Fix the [n-site phosphorylation network](n-site-phosphorylation-network.md), with positive integer $n$ and strictly positive reaction-rate vector $\kappa$. Use its species order and complex numbering. Let $Y$ be the matrix whose rows are the complex vectors $y_1,\dots,y_{4n+2}$, and let $A_\kappa\in\mathbb{R}^{(4n+2)\times(4n+2)}$ be the complex rate matrix: for $c\neq c'$ its entry $(A_\kappa)_{cc'}$ is the rate of the reaction $y_c\to y_{c'}$ (and $0$ if there is no such reaction), and each diagonal entry is $(A_\kappa)_{cc}=-\sum_{c'\neq c}(A_\kappa)_{cc'}$.

The network's complex-to-species rate matrix is defined by

$$
\Sigma_n=Y^tA_\kappa^t
\in\mathbb{R}^{(3n+3)\times(4n+2)},
$$

where $t$ denotes transpose. The rows of $\Sigma_n$ follow the species order, and its columns follow the complex numbering.

## Depends on

- [The n-site phosphorylation network](n-site-phosphorylation-network.md)

## Proof depends on

None.

## Sources

- M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, Chemical reaction systems with toric steady states, Bull. Math. Biol. 74 (2012), 1027–1065, Section 4.2, row description of $\Sigma_n$. <https://doi.org/10.1007/s11538-011-9685-x>
