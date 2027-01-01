# A bound from small powers and a weak estimate of the logarithm

Write $B_\rho$ for the open ball of radius $\rho$ about the origin of $\mathbb R^n$. Let $K\ge1$ and $\gamma>0$. There is a constant $A$ that depends only on $n$, $K$ and $\gamma$ with the following property. Let $f>0$ be an integrable function on $B_1$ such that

1. for all $0<p\le1$ and all $\frac12\le\rho'<\rho\le1$,

    $$
    \operatorname*{ess\,sup}_{B_{\rho'}}f\le\Bigl(\frac K{(\rho-\rho')^\gamma}\int_{B_\rho}f^p\,dx\Bigr)^{1/p};
    $$

2. $|\{x\in B_1:\log f(x)>s\}|\le K/s$ for all $s>0$.

Then $\operatorname*{ess\,sup}_{B_{1/2}}f\le A$.

## Expansion

First find the locator of the lemma of Bombieri and Giusti on Harnack's inequality of which this is a form, and compare the hypotheses. The proof estimates the supremum on a ball by three quarters of the logarithm of the supremum on a slightly larger one.

## Sources

- E. Bombieri and E. Giusti, Harnack's inequality for elliptic differential equations on minimal surfaces, *Invent. Math.* 15 (1972), 24–46 (not read; unverified), for a lemma of this kind.
- The form given here and its proof are derived here.
