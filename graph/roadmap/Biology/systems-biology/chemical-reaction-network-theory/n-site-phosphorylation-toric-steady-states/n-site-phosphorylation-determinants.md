# Determinant data for the n-site phosphorylation system

Fix the [n-site phosphorylation network](n-site-phosphorylation-network.md), with positive integer $n$ and strictly positive reaction-rate vector $\kappa$. Let $\Sigma''_n$ and $C(a)$ have the meanings given by the [reduced-matrix construction](n-site-phosphorylation-reduced-matrices.md).

The determinant data consist of

$$
D=\det(\Sigma''_n)
$$

and the following replacement determinants. For $1\leq j\leq n$ and $\ell(j)$ equal to one of $j$, $n+j+1$, $2n+j+2$, let $M_{\ell(j)}^{(j)}$ be $\Sigma''_n$ with its column carrying original label $\ell(j)$ replaced by $C(3n+j+2)$, without changing the other columns or their order. Define

$$
D_{\ell(j)}=-\det\bigl(M_{\ell(j)}^{(j)}\bigr).
$$

## Depends on

- [The n-site phosphorylation network](n-site-phosphorylation-network.md)
- [Complex-to-species rate matrix of the n-site phosphorylation system](n-site-phosphorylation-sigma-matrix.md)
- [Reduced matrices for the n-site phosphorylation system](n-site-phosphorylation-reduced-matrices.md)

## Proof depends on

None.

## Sources

- M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, Chemical reaction systems with toric steady states, Bull. Math. Biol. 74 (2012), 1027–1065, Section 4.2, definitions of $D$ and $D_{\ell(j)}$. <https://doi.org/10.1007/s11538-011-9685-x>
