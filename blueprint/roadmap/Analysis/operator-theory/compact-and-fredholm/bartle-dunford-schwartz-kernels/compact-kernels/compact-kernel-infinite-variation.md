# A compact density kernel can have infinite vector variation

On \(K=Q=\{0\}\cup\{1/(n+1):n\ge0\}\), the multiplication operator \(Tf(q)=qf(q)\) is compact. Its representing vector measure has infinite total variation, although it admits a norm-continuous L1 density kernel. Consequently it has no Bochner-integrable C(Q)-valued density with respect to a finite scalar measure.

## Proof outline

Finite coordinate truncations converge in operator norm because the tail weights tend to zero. The vector measure has μ(A)(q_n)=q_n1_A(q_n), μ(A)(0)=0, and norm countable additivity by uniform tail bounds. Finite singleton partitions give variation at least sum_{n<N}q_n, which diverges. For ν=sum2^(−n−1)δ_{q_n}, choose F(q_n)=q_n1_{q_n}/ν{q_n}, F(0)=0; its L1 norms q_n tend to zero. A Bochner-integrable vector density would have finite variation by the norm-density identity, a contradiction.

## Depends on

- [Compact C(K) operators exactly through norm-continuous L1 kernels](compact-density-kernel-representation.md)
- [Total variation of a Banach-valued measure](../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/measure-variation/total-variation.md)

## Proof depends on

- [Variation of a Bochner density is its norm density](../../../../../MeasureTheory/signed-vector-measures/banach-valued-vector-measures/bochner-densities/bochner-density-variation.md)

## Sources

- R. G. Bartle, N. Dunford and J. Schwartz, Weak Compactness and Vector Measures, Canadian Journal of Mathematics 7 (1955), 289–305. [Source edition](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S0008414X00030406). Theorem4.4 with the explicit compact diagonal construction; compare the fixed vector-integral specification’s infinite-variation diagonal example.
