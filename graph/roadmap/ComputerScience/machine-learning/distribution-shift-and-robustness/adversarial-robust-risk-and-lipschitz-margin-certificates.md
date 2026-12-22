# Adversarial robust risk and Lipschitz-margin certificates

This node collects the robust-risk definition for multiclass classifiers on a normed input space and
the margin certificate that guarantees a constant prediction on a norm ball.

## Expansion

1. **Robust 0-1 risk.** For a classifier $h:\mathbb R^d\to Y$ with a finite label set $Y$ of at least two elements, an input norm, a radius $\varepsilon\ge 0$, and a distribution $D$ on labeled inputs, define the robust-error event by the existence of an $x'$ with $\|x'-x\|\le\varepsilon$ and $h(x')\ne y$. Specify a measurability hypothesis or an outer-probability convention for taking its probability. At radius zero, identify the risk with the expected 0-1 loss under the chosen convention.
2. **Closed-ball margin certificate.** Use the linked local Lipschitz margin-radius result for this step. The conclusion required here is that $y$ is the unique maximizer throughout the closed radius-$\varepsilon$ ball for the chosen norm if each gap $f_y-f_j$ for $j\ne y$ is $L$-Lipschitz there and each center gap exceeds $L\varepsilon$, with $L>0$. For continuously differentiable scores on an $\ell^p$ ball with $1<p\le\infty$, the fixed-ball score-gap bound supplies the pairwise test using the maximum dual norm of the gradient difference. A non-strict threshold does not by itself rule out a tie.
3. **From certification to robust risk.** Show that if $h$ always selects a score maximizer and the certificate gives the true label $y$ as the unique maximizer throughout the closed radius-$\varepsilon$ ball about $x$, then $(x,y)$ is outside the robust-error event.

## Depends on

- [The 0-1 loss as an abstract loss](../pac-learning/risk-of-the-0-1-loss/zero-one-loss.md)

## Proof depends on

- [Certified robustness radius from local Lipschitz constants and class margins](certified-neural-network-verification/lipschitz-margin-certified-robustness-radius.md)
- [A fixed-ball gradient bound for a competing score](fixed-ball-score-gap-gradient-bound.md)

## Sources

- M. Hein and M. Andriushchenko, *Formal guarantees on the robustness of a classifier against
  adversarial manipulation*, NeurIPS 2017; arXiv:1705.08475, Theorem 2.1.
  <https://arxiv.org/abs/1705.08475>
