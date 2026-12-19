# Maximum functional degree on a finite abelian p-group

Fix a prime $p$ and positive integers $r,\beta,\alpha_1,\ldots,\alpha_r$ with $\alpha_1\ge\cdots\ge\alpha_r$. Let $A$ and $B$ be abelian groups, written additively, with

$$
A\cong\bigoplus_{i=1}^{r}\mathbb Z/p^{\alpha_i}\mathbb Z,
\qquad \exp(B)=p^\beta.
$$

Here $p^\beta$ is the least positive integer annihilating every element of $B$; $B$ need not be finite. For any function $f:A\to B$ and any $a\in A$, write $(\Delta_a f)(x)=f(x+a)-f(x)$. Set $\operatorname{fdeg}(0)=-\infty$. For $f\ne 0$, its functional degree is the least integer $d\ge0$ for which $\Delta_{a_1}\cdots\Delta_{a_{d+1}}f$ is identically zero for every choice of $a_1,\ldots,a_{d+1}\in A$; if no such $d$ exists, its degree is $+\infty$.

Let $\delta(A,B)$ be the supremum of these degrees over **all functions** $A\to B$, without requiring additivity. Then

$$
\delta(A,B)=\sum_{i=1}^{r}(p^{\alpha_i}-1)+(\beta-1)(p-1)p^{\alpha_1-1}.
$$

## Depends on

- The same [Prime number](../../../NumberTheory/primes-primality/prime-number.md) occurs in both hypotheses. In the [Invariant factor decomposition of finite abelian groups](../../../GroupTheory/abelian-groups/structure-of-finitely-generated-abelian-groups/equiv-direct-sum-invariant-factors-of-fi.md) each summand here is a [Cyclic group](../../../GroupTheory/group-basics/cyclic-groups/cyclic-group.md) of prime-power order; we list their orders from largest to smallest.
- In the additive notation for an [Abelian group](../../../GroupTheory/group-basics/abelian-group.md), exact exponent $p^\beta$ means $p^\beta b=0$ for every $b\in B$ but $p^{\beta-1}b\ne0$ for some $b\in B$ (`AddMonoid.exponent`; §2.2, p. 4).
- A forward difference (`fwdDiff`) subtracts the original function from its translate; in a mixed difference the direction may change at every step (§2.3, pp. 4–5).
- The [Least upper bound of a subset](../../../Order/ordered-sets/supremum.md) is taken in the ordered set of nonnegative integers with $-\infty$ and $+\infty$ adjoined, including the degree of the zero function (§§2.1–2.3, pp. 3–6).

## Proof depends on

- Theorem 4.7 (p. 16) gives $\delta(\mathbb Z/p^\alpha\mathbb Z,C)=(\gamma(p-1)+1)p^{\alpha-1}-1$ for an abelian target $C$ of exponent $p^\gamma$, with $\alpha,\gamma\ge1$.
- Theorem 4.8 (pp. 16–17) expresses the supremum for this direct sum as the maximum of $\sum_i\delta(\mathbb Z/p^{\alpha_i}\mathbb Z,\mathbb Z/p^{b_i+1}\mathbb Z)$ over nonnegative $b_i$ summing to $\beta-1$; the largest weight in that expression is $p^{\alpha_1-1}$ (proof of Theorem 4.9(c), pp. 18–19).
- [Augmentation-ideal criterion for functional degree](augmentation-ideal-criterion-for-functional-degree.md)
- [Faithfulness of translation on the full function group](faithfulness-of-translation-on-the-full-function-group.md)

## Expansion


The augmentation-ideal lemmas relate mixed differences to powers of the ideal and show that the full function group detects nonzero ring elements. Develop the cyclic degree computation (Theorem 4.7) and the p-primary direct-sum theorem (Theorem 4.8), then use their maximum formula to obtain the stated bound in Theorem 4.9(c).

## Sources

- Pete L. Clark and Uwe Schauz, [*Functional degrees and arithmetic applications, I: The set of functional degrees*](https://doi.org/10.1016/j.jalgebra.2022.05.035), *Journal of Algebra* **608** (2022), 691–718. Locators for [arXiv:2201.02763v1](https://arxiv.org/abs/2201.02763v1): conventions on degrees and the supremum, pp. 2, 4–6; Definition 2.3, p. 5; Theorems 4.7 and 4.8, p. 16; Theorem 4.9(c) and its proof, pp. 18–19.
