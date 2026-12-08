# Capped block rejection sampling from fair bits

Let $\mu$ be a target probability distribution on a finite nonempty set $S$, equipped with its discrete measurable structure, with dyadic weights relative to blocks of $k$ fair bits, where $k \in \mathbb{N}$: there is a map $f$ from a subset $A \subseteq \{0,1\}^k$ onto $S$ whose fibers have sizes proportional to $\mu$, namely $|\{b \in A : f(b)=s\}| = |A|\mu(\{s\})$ for every $s \in S$. The procedure that draws up to $T$ independent uniform $k$-bit blocks, where $T \in \mathbb{N}$, returns the image of the first block in $A$, and otherwise returns a fixed fallback element $d \in S$, has output distribution within statistical distance $(1 - |A|/2^k)^T$ of $\mu$. Statistical distance means $\sup_{B \subseteq S} |\nu(B)-\mu(B)|$, where $\nu$ is the output law, and the procedure includes $T=0$, when it returns the fallback.

In particular, for every positive integer $m$, a uniform element of $\{0, \dots, m-1\}$ is sampled from $\lceil\log_2 m\rceil$-bit blocks with distance at most $2^{-T}$: read each block as a little-endian binary integer, accept values below $m$, and return a fixed fallback in $\{0, \dots, m-1\}$ if all $T$ blocks reject. This includes $m=1$, using zero-bit blocks.

## Expansion

Statement prerequisites:

- [Total variation distance between finite measures](../../../Probability/convergence-of-measures/total-variation-distance/total-variation-dist.md)

Proof prerequisites:

- [Repeated simulation attempts with independent success coins](../../cryptography/security-games/computational-indistinguishability-of-ensembles/repeated-attempts-with-independent-success-coins.md)

## Sources

- D. E. Knuth, "The Art of Computer Programming, Volume 2: Seminumerical Algorithms", 3rd edition, Addison-Wesley, 1997.
- D. Boneh and V. Shoup, "A Graduate Course in Applied Cryptography", draft textbook, version 0.6, 2023.
