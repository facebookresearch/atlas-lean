# Learning incoherent dictionaries from noiseless samples

Let $n,m,k$ be positive integers tending to infinity, with $m>n$ and $k\le m$. The unknown dictionary $A\in\mathbb R^{n\times m}$ has unit columns $A_i$ and is $\mu$-incoherent in the sense used in the estimates: $|\langle A_i,A_j\rangle|\le\mu/\sqrt n$ for $i\ne j$, with $\mu>0$.

The observations are $Y=AX\in\mathbb R^n$ for independent draws of $X$ from a common law in $\Gamma$ on $\mathbb R^m$. Each code $X$ has exactly $k$ nonzero coordinates, and conditional on its support the nonzero values are independent with mean zero. Every coordinate $i$ satisfies $c_1k/m\le\Pr(X_i\ne 0)\le c_2k/m$ for the constants $0<c_1\le c_2$ of the class $\Gamma$, which do not depend on $i$ or on $n,m,k$.

For a target accuracy $0<\varepsilon<1$, a randomized polynomial-time algorithm returns a dictionary $\widehat A$ columnwise $\varepsilon$-close to $A$ up to signs and permutation with probability at least $1-n^{-\Delta}$ for a sufficiently large constant $\Delta$. The two alternatives below give sufficient sample counts $p_1$ and $p_2$, respectively.

**Bounded three-wise moments.** For a sufficiently small universal $c>0$, the sparsity bound and sample requirement are

$$
k\le c\min\left\{m^{2/5},\frac{\sqrt n}{\mu\log n}\right\},
\qquad
p_1=\Omega\left(\frac{m^2}{k^2}\log m+mk^2\log m+m\log m\log(1/\varepsilon)\right).
$$

**Bounded $\ell$-wise moments.** For fixed integer $\ell\ge 3$ and a sufficiently small $c_\ell>0$ depending only on $\ell$, the corresponding bounds are

$$
k\le c_\ell\min\left\{m^{(\ell-1)/(2\ell-1)},\frac{\sqrt n}{\mu\log n}\right\},
\qquad
p_2=\Omega\left((m/k)^{\ell-1}\log m+mk^2\log m\log(1/\varepsilon)\right).
$$

In regime $j\in\{1,2\}$ the running time is $\widetilde O(p_j^2 n)$, suppressing polylogarithmic factors, counting operations on real sample coordinates as in the clustering and refinement algorithms.

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](../mutual-coherence-of-a-unit-norm-frame.md)
- [Overcomplete sparse dictionary and sparse autoencoder model](../sparse-autoencoder-and-dictionary-model.md)
- [Sparse coefficient laws and support moments for dictionary learning](sparse-coefficient-laws-and-support-moments.md)
- [Columnwise accuracy up to signs and permutation](columnwise-dictionary-accuracy.md)
- [Independent random variables](../../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Conditional Probability](../../../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/conditional-probability.md)
- [Expected value of a random variable](../../../../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Inner products of sparse samples with disjoint supports](inner-products-of-samples-with-disjoint-supports.md)
- [Large intersections under a three-wise support moment bound](large-intersections-of-sparse-supports.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../../../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)
- [Gerschgorin's circle theorem](../../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/gerschgorin-circle-theorem.md)
- Recovery of overlapping clusters by common-neighbour counts (Theorems 13 and 41, with the trimming step of Appendix A.1 in the three-wise case).
- Estimation from relative signs and averaging within clusters (Theorem 14), followed by contraction of the column error on fresh samples (Theorem 15).

## Sources

- S. Arora, R. Ge and A. Moitra, [*New Algorithms for Learning Incoherent and Overcomplete Dictionaries*](https://proceedings.mlr.press/v35/arora14.pdf), COLT 2014, PMLR 35, 779–806, §1, Definition 1 (scaling), §1.2, Definitions 2 and 3 and Theorem 4 (first two cases); §1.3 and Appendix G (support size and probability convention); Appendices A and C, proofs of Lemmas 25 and 32 (absolute coherence); §§2–4 and Appendices A, B, D and E (algorithms and bounds).
