# Augmentation-ideal criterion for functional degree

**Lemma (Clark and Schauz, Lemma 3.7, §3.2, p. 9).** Let $A$ and $B$ be additive abelian groups. Let $R=\mathbb{Z}$, or let $R=\mathbb{Z}/N\mathbb{Z}$ when $B$ has finite exponent $N$. The group ring $R[A]$ acts on all functions $A\to B$ by extending the translations $([a]\cdot f)(x)=f(x+a)$ linearly over $R$. Let $I$ be the kernel of the coefficient-sum map $R[A]\to R$. For any function $f:A\to B$ and any integer $n\ge 0$, the following conditions are equivalent:

- Every element of $I^{n+1}$ acts as zero on $f$.
- Every mixed difference $\Delta_{a_1}\cdots\Delta_{a_{n+1}}f$ is zero, where $(\Delta_a f)(x)=f(x+a)-f(x)$ and the directions range independently over $A$.

The second condition means that $f$ has functional degree at most $n$, with the zero function assigned degree $-\infty$.

## Depends on

- The translation action and its reduction modulo the finite exponent of $B$ are described in §3.1, p. 7. The mixed-difference convention for functional degree is Definition 2.3, §2.3, p. 5.

## Proof depends on

- [Generators for powers of the augmentation ideal](generators-for-powers-of-the-augmentation-ideal.md): take $S=A$ and note that $[a]-[0]$ acts as $\Delta_a$ (§3.2, p. 9).

## Sources

- Pete L. Clark and Uwe Schauz, [*Functional degrees and arithmetic applications, I: The set of functional degrees*](https://doi.org/10.1016/j.jalgebra.2022.05.035), *Journal of Algebra* **608** (2022), 691–718. [arXiv:2201.02763v1](https://arxiv.org/abs/2201.02763v1), §2.3, Definition 2.3, p. 5; §3.1, p. 7; §3.2, Lemmas 3.6(b) and 3.7, p. 9.
