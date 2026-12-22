# An infinite-label separation of realizable and agnostic learning

Let $\ell:\mathbb R\times\mathbb R\to[0,\infty)$ be a loss such that $a\mapsto\ell(a,b)$ is continuous for each fixed $b$, and $\ell(a,b)=0$ exactly when $a=b$. Set $X=\{1,2,\ldots\}$ and $Y=[0,2]$, and restrict the loss to predictions and labels in $Y$. For each function $f:X\to\{0,1\}$ that is nonzero at only finitely many inputs, define $s_f=\sum_{j=1}^{\infty}2^{-j}f(j)$ and $h_f(x)=f(x)+s_f$. Let $H$ consist of all these $h_f$.

For any input distribution on $X$, one example labeled by a target $h_f\in H$ suffices to recover that target exactly. But $H$ is not agnostically PAC learnable, even for finitely supported data laws with deterministic labels in $\{0,1\}$. More precisely, there are $\varepsilon_0,\delta_0\in(0,1)$ such that for every sample size and every possibly randomized learner with output $g:X\to Y$, some such law $D$ makes $R_D(g)>\inf_{h\in H} R_D(h)+\varepsilon_0$ with probability greater than $\delta_0$, where $R_D(u)=\mathbb E_{(x,y)\sim D}[\ell(u(x),y)]$ and probability is over the training sample and the learner's randomness.

## Depends on

- [Proper and improper PAC learners and sample complexity](proper-and-improper-pac-sample-complexity.md)
- [Agnostic PAC learnability for a general loss](../../../agnostic-pac-learning/is-agnostic-paclearnable.md)

## Proof depends on

None.

## Sources

- M. Hopkins, D. M. Kane, S. Lovett, and G. Mahajan, "Realizable learning is all you need", TheoretiCS 3 (2024), Article 2, doi:10.46298/theoretics.24.2, Section 6.1, Proposition 6.1, p. 25.
