# The symmetric steady state of the core–periphery model

In [Krugman's core–periphery model](krugman-core-periphery-model.md):

**Theorem.**

1. At $\lambda = 1/2$ the instantaneous equilibrium system has the solution $w_1 = w_2 = 1$, $Y_1 = Y_2 = 1/2$ and $G_1 = G_2 = \bigl[(1 + T^{1-\sigma})/2\bigr]^{1/(1-\sigma)}$, at which $v_1 = v_2$; hence $1/2 \in \mathcal L_0$.
2. For every $\lambda_0 \in [0, 1]$, $\lambda_0 \in \mathcal L_0$ if and only if $1 - \lambda_0 \in \mathcal L_0$.

**Proof.** (1) With $\lambda = 1/2$ and $w_1 = w_2 = 1$, the income equations give $Y_j = \mu/2 + (1 - \mu)/2 = 1/2$, and the price-index equations give $G_j^{1-\sigma} = (1 + T^{1-\sigma})/2$. The wage equations then read

$$1 = \tfrac12 G_1^{\sigma-1} + T^{1-\sigma}\tfrac12 G_2^{\sigma-1} = \tfrac12(1 + T^{1-\sigma})\cdot\frac{2}{1 + T^{1-\sigma}} = 1,$$

and symmetrically for region 2, so this is a solution; since $w_1 = w_2$ and $G_1 = G_2$, $v_1 = w_1G_1^{-\mu} = v_2$.

(2) Exchanging the labels of the two regions maps a solution $(Y_1, Y_2, G_1, G_2, w_1, w_2)$ of the system at $\lambda$ to the solution $(Y_2, Y_1, G_2, G_1, w_2, w_1)$ at $1 - \lambda$: the six equations are carried into one another, and $v_1 - v_2$ changes sign. So an instantaneous equilibrium with $v_1 = v_2$ exists at $\lambda_0$ exactly when one exists at $1 - \lambda_0$.

## Depends on

- [Krugman's core–periphery model](krugman-core-periphery-model.md)

## Proof depends on

None beyond the statement prerequisites.

## Sources

- F. Robert-Nicoud, "The structure of simple ‘New Economic Geography’ models (or, On identical twins)", *Journal of Economic Geography* 5(2):201–234, 2005, <https://doi.org/10.1093/jnlecg/lbh037>: Section 2.5, Lemma 1 and its proof ("immediate by virtue of the symmetry of the model"). The page writes out the symmetric solution and the relabeling argument. (Read in the published version.)
