# Catoni's influence function and M-estimator

Catoni's $M$-estimator replaces the unbounded linear score of the sample mean by a nondecreasing influence function $\psi$ sandwiched between $-\log(1 - x + x^2/2)$ and $\log(1 + x + x^2/2)$, damping extreme observations at scale $\alpha > 0$.

A **Catoni influence function** is a continuous, nondecreasing function $\psi : \mathbb{R} \to \mathbb{R}$ satisfying, for all $x \in \mathbb{R}$,

$$
-\log\left(1 - x + \frac{x^2}{2}\right) \le \psi(x) \le \log\left(1 + x + \frac{x^2}{2}\right).
$$

The page assumes that $\psi$ is continuous; Catoni's Section 2 asks only that $\psi$ be non-decreasing.

Because $1 \pm x + x^2/2 = (1 \pm x/2)^2 + x^2/4 \ge 1/2 > 0$, both logarithms are well defined on all of $\mathbb{R}$. The **widest choice** compatible with these inequalities (Catoni Equation (2.2)) is $\psi_W(x) = \operatorname{sign}(x) \log(1 + |x| + x^2/2)$, and the **narrowest choice** (Catoni Equation (2.3)) is

$$
\psi_N(x) = \begin{cases} \log(2), & x \ge 1, \\ -\log(1 - x + x^2/2), & 0 \le x < 1, \\ \log(1 + x + x^2/2), & -1 < x < 0, \\ -\log(2), & x \le -1. \end{cases}
$$

Given real observations $X_1, \dots, X_n$ ($n \ge 1$) and scale parameter $\alpha > 0$, define the empirical score $r_\alpha(\theta) = \frac{1}{\alpha n} \sum_{i=1}^n \psi(\alpha(X_i - \theta))$, replacing the linear sample-mean score $\frac{1}{n} \sum_{i=1}^n (X_i - \theta)$. **Catoni's $M$-estimator** $\hat{\mu}_\alpha$ is any root $\theta \in \mathbb{R}$ solving $r_\alpha(\theta) = 0$.

## Depends on

- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)

## Proof depends on

- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)

## Sources

- O. Catoni, *Challenging the empirical mean and empirical variance: a deviation study*, Annales de l'Institut Henri Poincaré, Probabilités et Statistiques 48(4) (2012), 1148–1185, Section 2, Equations (2.1)–(2.3). <https://doi.org/10.1214/11-AIHP454>
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Section 2.2. <https://doi.org/10.1007/s10208-019-09427-x>
