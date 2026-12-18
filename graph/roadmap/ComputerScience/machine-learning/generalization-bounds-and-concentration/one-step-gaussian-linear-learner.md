# One-step Gaussian linear learning problem

Fix positive integers $m,K,D$ and $u\in\mathbb R^K$ with Euclidean norm $m^{-1/2}$. The data law $\mathcal D$ on $(\mathbb R^K\times\mathbb R^D)\times\{-1,1\}$ draws a fair sign $Y$ and an independent centered Gaussian $X_2$ with covariance $(32/D)I_D$, where $I_D$ is the $D\times D$ identity, and sets $X_1=2Yu$. For an ordered sample $S=(((x_{1,i},x_{2,i}),y_i))_{i=1}^m$ of $m$ independent draws from $\mathcal D$, the one-step learner returns the score

$$
h_S(a,b)=\langle 2mu,a\rangle+\left\langle\sum_{i=1}^m y_i x_{2,i},b\right\rangle,\qquad (a,b)\in\mathbb R^K\times\mathbb R^D.
$$

The brackets are Euclidean inner products. These weights are the unit-step update from zero in the direction that increases the sum of the signed linear scores.

## Depends on

None.

## Proof depends on

None.

## Sources

- Vaishnavh Nagarajan and J. Zico Kolter, "Uniform convergence may be unable to explain generalization in deep learning", NeurIPS (2019), arXiv:1902.04742v4, Section 3.1, Setup, p. 7; Appendix E, p. 20.
