# Rank-one recursion for the self-normalized noise sum

Under the [Bernstein self-normalized martingale setup](bernstein-self-normalized-martingale-data.md), for every $t\ge1$ the squared self-normalized radius obeys

$$
r_t^2\le
\sum_{i=1}^t\frac{2\eta_i x_i^{\mathsf T}Z_{i-1}^{-1}d_{i-1}}{1+w_i^2}
+\sum_{i=1}^t\frac{\eta_i^2w_i^2}{1+w_i^2}.
$$

## Depends on

- [Bernstein self-normalized martingale setup](bernstein-self-normalized-martingale-data.md)

## Proof depends on

- [Woodbury identity for positive definite matrices](../../../../../../LinearAlgebra/matrix-decompositions/variational-data-assimilation-3d-var/woodbury.md)
- [Outer-product update of the Gram matrix](../../../multi-armed-bandits/linear-bandits/elliptical-gram-succ.md)

## Proof outline

Since $d_t=d_{t-1}+x_t\eta_t$, apply the rank-one inverse formula to $Z_t=Z_{t-1}+x_tx_t^{\mathsf T}$ and expand $d_t^{\mathsf T}Z_t^{-1}d_t$. The two resulting increments telescope to the displayed inequality.

## Sources

- D. Zhou, Q. Gu and Cs. Szepesvári, "Nearly Minimax Optimal Reinforcement Learning for Linear Mixture Markov Decision Processes", *Proceedings of the 34th Conference on Learning Theory*, PMLR 134 (2021), 4532–4576, Appendix B.1, equations (24) and (35). [Published paper](https://proceedings.mlr.press/v134/zhou21a.html).
