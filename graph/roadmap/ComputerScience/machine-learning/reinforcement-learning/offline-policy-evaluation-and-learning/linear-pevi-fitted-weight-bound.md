# Norm of the fitted weight in pessimistic value iteration

Run pessimistic value iteration with the linear ridge updates on $K$ trajectories with horizon $H$, dimension $d$, rewards in $[0,1]$, regularization $\lambda>0$ and penalty scale $\beta>0$. At every stage $h\in\{1,\ldots,H\}$ the fitted vector satisfies

$$
\|\widehat w_h\|_2\le H\sqrt{Kd/\lambda}.
$$

## Depends on

- [Ridge updates for pessimistic value iteration in linear MDPs](linear-pevi-algorithm.md)

## Proof depends on

- [The ridge matrix is positive definite](../../supervised-learning/least-squares-ridge-and-lasso-regression/pos-def-ridge.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../Analysis/hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Y. Jin, Z. Yang and Z. Wang, [*Is Pessimism Provably Efficient for Offline RL?*](https://proceedings.mlr.press/v139/jin21e/jin21e.pdf), ICML 2021, PMLR 139, Algorithm 2, (4.6); [supplement](https://proceedings.mlr.press/v139/jin21e/jin21e-supp.pdf), §E.2, Lemma E.1 (second bound), (E.4). See also [arXiv:2012.15085v3](https://arxiv.org/abs/2012.15085v3), Appendix B.2, Lemma B.1.
