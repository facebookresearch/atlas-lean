# Mean pedigree inbreeding under Wright–Fisher mating

Take $N\ge1$ contemporary diploids in a fixed finite pedigree with unrelated, non-inbred founders
as generation zero. They need not themselves be founders. In each new generation the $N$ offspring
fill their $2N$ parental slots by independent uniform draws from the preceding generation, with
replacement and independently of the past. At one locus, throughout the pedigree, each non-founder
inherits one copy from each chosen parent by independent fair draws, also independent of the pedigree
choices. Two copies are identical by descent exactly when they have the same founder origin.

Write $P_t$ for the pedigree through generation $t\ge0$, recording parents but not transmissions.
Given $P_t$, let $F_j$ be the probability of identity of the two copies of individual $j$ in that
generation, and let $\varphi_{jk}$ be the probability of identity of independent uniform draws of
one copy from $j$ and one from $k$. Write $\bar F_t=N^{-1}\sum_j F_j$. In contrast, let $G_t$ be
the **unconditional** probability of identity of an ordered pair of distinct copies drawn uniformly
from the $2N$ in generation $t$, independently of the pedigree and transmissions. This averages over
both the pedigree and the transmissions, including those in the initial pedigree.

Given $P_t$, the $N$ inbreeding coefficients in generation $t+1$ are independent draws from the
$N^2$ entries of the kinship table $(\varphi_{jk})$, with equal weight per entry. In particular,

$$\mathbb E[\bar F_{t+1}\mid P_t]=\frac{1+\bar F_t}{2N}+\frac{1}{N^2}\sum_{j\ne k}\varphi_{jk}.$$

The within-individual and between-individual contributions to $G_t$ satisfy

$$(2N-1)G_t=\mathbb E[\bar F_t]+\frac{2}{N}\sum_{j\ne k}\mathbb E[\varphi_{jk}].$$

Both sums run over ordered pairs of different individuals and are empty for $N=1$.
The expected mean inbreeding in the next generation is

$$\mathbb E[\bar F_{t+1}]=\frac{1}{2N}+\left(1-\frac{1}{2N}\right)G_t=G_{t+1}.$$

For $N=2$ starting with two unrelated, non-inbred founders, each offspring in generation one
has inbreeding $1/2$ if selfed and zero otherwise. The realized $\bar F_1$ is one quarter of the
number of selfed offspring. Its values $0,1/4,1/2$ have probabilities $1/4,1/2,1/4$, respectively,
so $\bar F_1$ is not determined by $\bar F_0$.

## Depends on

- [Pedigree](../pedigree-kinship-and-inbreeding/pedigree.md)
- [Inbreeding coefficient under gene dropping](../pedigree-kinship-and-inbreeding/inbreeding.md)
- [Kinship coefficient under gene dropping](../pedigree-kinship-and-inbreeding/gene-drop-kinship.md)
- [Probability of non-identity of two distinct gene copies](../../population-genetics/effective-population-size/non-identity-prob.md)

## Proof depends on

- [Inbreeding coefficient is the kinship of the parents](../pedigree-kinship-and-inbreeding/inbreeding-of-parents-eq-some.md)
- [Self-kinship under gene dropping](../pedigree-kinship-and-inbreeding/gene-drop-kinship-self.md)
- [Founders are not inbred](../pedigree-kinship-and-inbreeding/inbreeding-of-parents-eq-none.md)
- [Zero kinship with an unrelated founder](../pedigree-kinship-and-inbreeding/gene-drop-kinship-of-parents-eq-none.md)
- [Symmetry of identity by descent](../pedigree-kinship-and-inbreeding/ibd-comm.md)
- [Law of total expectation for a finite-valued conditioning variable](../../../Probability/moments/law-of-total-expectation-for-a-finite-partition/integral-eq-sum-measure-real-mul-integra.md)
- [Wright–Fisher recursion for non-identity under fluctuating population size](../../population-genetics/effective-population-size/effective-size-under-fluctuating-population-size.md)

## Expansion

Distinguish the conditional law of the kinship table draws from the comparison of the two sampling
rules for gene copies. The comparison must account for the initial pedigree when the initial diploids
are not founders.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington, December 2019, §V.6, pp. 226–227, (V-15) and (V-18), and §VI.3, p. 255, <https://felsenst.github.io/pgbook/pgbook.pdf> (kinship, founder and diploid sampling conventions).
- The conditional sampling law, the relation between mean pedigree inbreeding and distinct-copy identity, and the two-founder distribution are derived here.
