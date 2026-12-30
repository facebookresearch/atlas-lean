# Schur coefficients of the wedge vertex operators

Use the charged semi-infinite wedge over a commutative $\mathbb Q$-algebra. For each charge $n\in\mathbb Z$, partition $\lambda$, and sequence of formal times $\mathbf x=(x_j)_{j\ge1}$, the vertex operators satisfy

$$
\langle v_{\lambda,n},\Gamma_-(\mathbf x)v_n\rangle
=\langle v_n,\Gamma_+(\mathbf x)v_{\lambda,n}\rangle
=s_\lambda(P),\qquad P=(j x_j)_{j\ge1},
$$

where $s_\lambda(P)$ is the Schur function evaluated at the indicated power sums and $s_{\varnothing}=1$.

To compute the coefficient on the left, define $h_r$ by $\sum_{r\ge0}h_r w^r=\exp(\sum_{j\ge1}x_jw^j)$ for a formal variable $w$, and set $h_r=0$ for $r<0$. The raising currents are induced by the one-particle shifts $e_k\mapsto e_{k+j}$ for $j>0$. Exponentiating those shifts gives the one-particle map $e_k\mapsto\sum_{r\ge0}h_r e_{k+r}$. Its wedge coefficient is the determinant with $(i,j)$ entry $h_{\lambda_i-i+j}$ for $1\le i,j\le L$, for any $L$ at least the number of nonzero parts of $\lambda$. Indeed the two wedges agree in the tail, and the unchanged tail adds a triangular block with diagonal $h_0=1$ because the shifts only raise positions. The determinant is the Jacobi–Trudi expression for $s_\lambda(P)$ in the convention $p_j=j x_j$. Transposing $\alpha_{-j}$ gives $\alpha_j$, yielding the second coefficient.

## Depends on

- [Charged semi-infinite wedge and its operators](charged-semi-infinite-wedge.md)

## Proof depends on

- [Charged semi-infinite wedge and its operators](charged-semi-infinite-wedge.md)

## Sources

- A. Okounkov, [*Toda equations for Hurwitz numbers*](https://intlpress.com/site/pub/files/_fulltext/journals/mrl/2000/0007/0004/MRL-2000-0007-0004-a010.pdf), Math. Res. Lett. 7 (2000), §2.2, p. 449 (power-sum Schur convention), and §2.5, pp. 450–451 (time rescaling and the Schur-to-wedge matrix coefficients used in (7)).
