# Exact sparse feature recovery by l1 minimization under mutual coherence

If a unit-column dictionary $D$ satisfies $(2s - 1)\mu(D) < 1$, then basis pursuit ($\ell_1$ minimization) uniquely and exactly recovers every $s$-sparse feature vector $z$ from its superimposed activation $x = Dz$.

Let $d \ge 1$, $m \ge 2$, and $s \ge 1$, and let $D \in \mathbb{R}^{d \times m}$ have unit-norm columns with mutual coherence $\mu = \mu(D)$ satisfying

$$
(2s - 1)\mu < 1
$$

(equivalently $s < \frac{1}{2}(1 + 1/\mu)$ when $\mu > 0$, or any $s \ge 1$ when $\mu = 0$).

Then for every $s$-sparse vector $z \in \mathbb{R}^m$ ($\|z\|_0 \le s$), $z$ is the unique optimal solution of the convex basis-pursuit program

$$
\min_{\tilde{z} \in \mathbb{R}^m} \|\tilde{z}\|_1 \qquad \text{subject to} \qquad D \tilde{z} = D z.
$$

**Proof outline.** For any nonzero kernel vector $h \in \ker(D) \setminus \{0\}$ and any index set $S$ with $|S| \le s$, using $D h = 0$ gives $h_j = -\sum_{k \ne j} \langle d_j, d_k \rangle h_k$, hence $|h_j| \le \mu (\|h\|_1 - |h_j|)$ and $(1 + \mu)|h_j| \le \mu \|h\|_1$. Summing over $j \in S$ yields $(1 + \mu)\|h_S\|_1 \le s\mu \|h\|_1$, so $\|h_S\|_1 < \frac{1}{2}\|h\|_1$ whenever $2s\mu < 1 + \mu$, which is precisely $(2s - 1)\mu < 1$. This establishes the strict null-space property of order $s$, which guarantees unique exact $\ell_1$ recovery.

## Depends on

- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)
- [Dictionary spark, sparse-representation uniqueness, and coherence lower bound](spark-and-coherence-lower-bound.md)

## Proof depends on

- [Dictionary spark, sparse-representation uniqueness, and coherence lower bound](spark-and-coherence-lower-bound.md)
- [Mutual coherence of a unit-norm dictionary or frame](mutual-coherence-of-a-unit-norm-frame.md)

## Background

- [Exact recovery of sparse vectors by $\ell_1$ minimization](../../../../Analysis/approximation-theory/sparse-recovery-under-the-restricted-isometry-pr/eq-of-sum-abs-le-of-has-rip.md): exact l1 sparse recovery under the restricted isometry property
- [Mutual coherence bounds the restricted isometry constant](coherence-implies-restricted-isometry.md): Gershgorin coherence-to-RIP bridge

## Sources

- D. L. Donoho and M. Elad, *Optimally sparse representation in general (nonorthogonal) dictionaries via $\ell^1$ minimization*, Proceedings of the National Academy of Sciences 100(5) (2003), 2197–2202, Theorem 7. <https://doi.org/10.1073/pnas.0437847100>
- R. Gribonval and M. Nielsen, *Sparse representations in unions of bases*, IEEE Transactions on Information Theory 49(12) (2003), 3320–3325, Theorem 1. <https://doi.org/10.1109/TIT.2003.820031>
- S. Foucart and H. Rauhut, *A Mathematical Introduction to Compressive Sensing*, Birkhäuser, 2013, Chapter 5 (coherence recovery by basis pursuit). <https://doi.org/10.1007/978-0-8176-4948-7>
