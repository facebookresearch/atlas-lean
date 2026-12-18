# Ma-Li complexity of spaced seed design

Computing the sensitivity of a given spaced seed, the probability that it hits a random homologous region, is NP-hard; separately, in the i.i.d. model the sensitivity can be computed exactly by a dynamic program exponential only in the seed span, and the complexity of finding an optimal seed is open.

A spaced seed is a binary word $q=q_1\cdots q_\ell$ with $q_1=q_\ell=1$, of span $\ell$ and weight $\lvert q\rvert_1$; it hits a binary similarity string $x$ of length $L$ at position $i$ if $x_{i+j-1}=1$ for every $j$ with $q_j=1$. In the i.i.d. model of a uniform homology region each $x_i$ equals $1$ independently with probability $p$, and the sensitivity of $q$ is the probability that it hits $x$ somewhere.

**Theorem (Ma–Li, 2007).** Under the hypotheses above, computing the sensitivity of a given spaced seed in a uniform homology region is NP-hard, in the setting of the source. Separately, for rational $p$ the sensitivity can be computed exactly by a dynamic program whose states are the last $\ell-1$ bits of $x$ together with a flag recording whether a hit has occurred, using a number of arithmetic operations on rationals equal to

$$
O\big(L\,2^{\ell}\big).
$$

The dynamic program is an elementary finite-state computation recorded here alongside the hardness result: it reads $x$ left to right, appending the next bit to a state gives a window $w$ of $\ell$ bits, and a hit is recorded when $w\wedge q=q$ bitwise, which can be read from a table of $2^\ell$ precomputed flags. The count is of arithmetic operations only. The source notes that the complexity of finding an optimal seed is open, and evaluation hardness does not imply optimization hardness.

## Depends on

None.

## Proof depends on

- [Cook–Levin theorem: SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Spaced seeds, hits and sensitivity in the i.i.d. similarity model.
2. NP-hardness of evaluating the sensitivity of a given seed.
3. Exact dynamic program over windows of the last l-1 bits.

## Sources

- [B. Ma and M. Li, *On the complexity of the spaced seeds*, Journal of Computer and System Sciences (2007)](https://doi.org/10.1016/j.jcss.2007.03.008)
