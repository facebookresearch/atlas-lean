# Faithfulness of translation on the full function group

**Lemma (Clark and Schauz, Lemma 3.2, §3.1, p. 7, finite-exponent case).** Let $A$ and $B$ be additive abelian groups, and suppose $B$ has finite exponent $N$. Set $R=\mathbb{Z}/N\mathbb{Z}$. The group $B^A$ of all functions $A\to B$, with pointwise addition, is a faithful $R[A]$-module under the action

$$
\left(\left(\sum_{a\in A}c_a[a]\right)\cdot f\right)(x)=\sum_{a\in A}c_a f(x+a).
$$

Here $[a]$ is the group-ring basis element indexed by $a$, the coefficients $c_a\in R$ have finite support, and multiplication by $c_a$ in $B$ uses any integer representative of $c_a$. Faithfulness means that if an element of $R[A]$ acts as zero on every function, that ring element is zero.

## Depends on

- The exponent of an [Abelian group](../../../GroupTheory/group-basics/abelian-group.md) is the least positive integer annihilating every group element, when such an integer exists (§2.2, p. 4).

## Proof depends on

- For a nonzero coefficient $c_{a_0}$, the exponent condition supplies $b\in B$ with $c_{a_0}b\ne 0$. Apply the ring element to the function supported at $0$ with value $b$ there, and evaluate at $-a_0$ to isolate $c_{a_0}b$ (proof of Lemma 3.2, §3.1, p. 7).

## Sources

- Pete L. Clark and Uwe Schauz, [*Functional degrees and arithmetic applications, I: The set of functional degrees*](https://doi.org/10.1016/j.jalgebra.2022.05.035), *Journal of Algebra* **608** (2022), 691–718. [arXiv:2201.02763v1](https://arxiv.org/abs/2201.02763v1), §2.2, p. 4; §3.1, Lemma 3.2 and its proof, p. 7.
