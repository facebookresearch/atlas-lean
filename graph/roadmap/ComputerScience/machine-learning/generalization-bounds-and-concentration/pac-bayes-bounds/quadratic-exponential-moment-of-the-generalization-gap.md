# Exponential moment of the squared generalization gap

Let $D$ be a probability measure on a measurable space $Z$, let $g:Z\to[0,1]$ be measurable, let $m\ge1$ be an integer, and let $S=(z_1,\ldots,z_m)$ be an i.i.d. sample from $D$. Write

$$\Delta=\mathbb E_{z\sim D}\,g(z)-\frac1m\sum_{i=1}^mg(z_i)$$

for the generalization gap of $g$. Then

$$\mathbb E_S\,e^{2(m-1)\Delta^2}\le m.$$

For a loss $\ell:H\times Z\to[0,1]$ and a hypothesis $h$, applied to $g=\ell(h,\cdot)$, this bounds $\mathbb E_S\,e^{2(m-1)(L_D(h)-L_S(h))^2}$ by $m$.

## Proof depends on

- [Exponential moment of the generalisation gap for one parameter](integral-pi-exp-le.md)

## Remarks

- The source deduces the bound from Hoeffding's inequality $\mathbb P_S[\Delta\ge\varepsilon]\le e^{-2m\varepsilon^2}$ for $\varepsilon>0$, through its Exercise 31.1, which asks to show that a random variable $X$ with $\mathbb P[X\ge\varepsilon]\le e^{-2m\varepsilon^2}$ satisfies $\mathbb E[e^{2(m-1)X^2}]\le m$. As stated, that hint covers only nonnegative $X$: it bounds the upper tail of $X$ and says nothing about its lower tail, while $\Delta$ can be negative.

## Sources

- S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning: From Theory to Algorithms*, Cambridge University Press (2014), <https://doi.org/10.1017/CBO9781107298019>; read in the authors' copy <https://www.cs.huji.ac.il/~shais/UnderstandingMachineLearning/understanding-machine-learning-theory-algorithms.pdf>, printed page numbers, proof of Theorem 31.1, p. 417: the claim that $\mathbb E_S[e^{2(m-1)\Delta(h)^2}]\le m$ for every $h$, with $\Delta(h)=L_D(h)-L_S(h)$, and Exercise 31.1, p. 417.
