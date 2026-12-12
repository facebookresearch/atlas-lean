# Expected and empirical loss of a posterior

Let $H$ and $Z$ be measurable spaces, let $\ell:H\times Z\to[0,1]$ be a jointly measurable loss, and let $Q$ be a probability measure on $H$, a posterior over hypotheses. The loss of $Q$ on an example $z\in Z$ is

$$\ell(Q,z)=\mathbb E_{h\sim Q}\,\ell(h,z).$$

For a probability measure $D$ on $Z$ and a sample $S=(z_1,\ldots,z_m)\in Z^m$, $m\ge1$, write $L_D(h)=\mathbb E_{z\sim D}\,\ell(h,z)$ for the [expected risk](../risk.md) and $L_S(h)=\frac1m\sum_{i=1}^m\ell(h,z_i)$ for the [empirical risk](../empirical-risk.md) of $h\in H$. The generalization loss and the training loss of $Q$ are

$$L_D(Q)=\mathbb E_{h\sim Q}\,L_D(h),\qquad L_S(Q)=\mathbb E_{h\sim Q}\,L_S(h).$$

By linearity of expectation, $L_D(Q)$ and $L_S(Q)$ are the expected and the empirical risk of the loss $z\mapsto\ell(Q,z)$. All of these lie in $[0,1]$.

## Depends on

- [Expected risk](../risk.md)
- [Empirical risk](../empirical-risk.md)

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press (2014), <https://doi.org/10.1017/CBO9781107298019>; read in the authors' copy <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>, printed page numbers, §31.1, p. 415: the loss $\ell(Q,z)$ of a posterior $Q$ and its generalization and training losses $L_D(Q)$ and $L_S(Q)$. The source does not state measurability conditions; here $H$ and $Z$ are measurable spaces and $\ell$ is jointly measurable, so that these expectations are defined.
