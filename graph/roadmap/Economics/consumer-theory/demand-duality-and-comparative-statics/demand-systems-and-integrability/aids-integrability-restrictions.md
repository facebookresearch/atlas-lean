# Almost ideal demand system integrability restrictions

The almost ideal demand system has budget shares linear in log prices and log real income; its parameters satisfy adding-up, homogeneity and Slutsky symmetry exactly under simple linear restrictions, while negativity is not implied.

**Setting.** Fix $n\ge2$, real parameters $\alpha_0,\alpha_i,\beta_i,\gamma_{ij}$, prices $p\in\mathbb{R}^n_{++}$ and income $m>0$. Define

$$
\log P(p)=\alpha_0+\sum_{k}\alpha_k\log p_k+\frac12\sum_{k,j}\gamma_{kj}\log p_k\log p_j,
$$

and budget shares $w_i(p,m)=\alpha_i+\sum_j\gamma_{ij}\log p_j+\beta_i\log\bigl(m/P(p)\bigr)$, with demands $x_i=w_im/p_i$.

**Theorem (Deaton and Muellbauer 1980).**

1. Adding-up, $\sum_iw_i=1$ for all $(p,m)$, holds if and only if $\sum_i\alpha_i=1$, $\sum_i\beta_i=0$ and $\sum_i\gamma_{ij}=0$ for every $j$.
2. Given adding-up, homogeneity of degree zero in $(p,m)$ holds if and only if $\sum_j\gamma_{ij}=0$ for every $i$.
3. Given adding-up and homogeneity, the Slutsky matrix is symmetric everywhere if and only if $\gamma_{ij}=\gamma_{ji}$ for all $i,j$.

Under the three restrictions the shares are those of the PIGLOG cost function

$$
\log c(u,p)=\log P(p)+u\,\beta_0\prod_kp_k^{\beta_k},\qquad\beta_0>0,
$$

This is a formal PIGLOG cost expression. It generates Marshallian demands on domains where it is a valid local expenditure function; this requires price monotonicity and concavity in addition to the displayed parameter restrictions. The linear restrictions alone imply neither nonnegative shares nor Slutsky negativity.

## Depends on

- [Muellbauer PIGL/PIGLOG exact aggregation](../aggregation-and-law-of-demand/muellbauer-pigl-aggregation.md)
- [Least cost of reaching a target utility](../../expenditure-function/expenditure.md)

## Proof depends on

None.

## Sources

- [Deaton and Muellbauer (1980), Economics and Consumer Behavior, Cambridge University Press](https://doi.org/10.1017/cbo9780511805653)
- Deaton and Muellbauer (1980), An almost ideal demand system, American Economic Review 70.
