# Binary syndrome decoding and Goppa code indistinguishability

The binary syndrome decoding problem $\mathrm{SD}(n, k, t)$ asks to recover a weight-$t$ error vector from its syndrome under a uniformly random parity-check matrix, forming the average-case hardness foundation of code-based cryptography.

Let $1 \le k < n$ and $1 \le t \le n$ be integers, and let $r = n - k$. Denote by $W_{n, t} = \{e \in \mathbb{F}_2^n : \mathrm{wt}_H(e) = t\}$ the set of binary vectors of exact Hamming weight $t$.

- **Search Syndrome Decoding** ($\mathrm{SD}(n, k, t)$): given a uniformly random full-rank matrix $H \in \mathbb{F}_2^{r \times n}$ and a syndrome $s = H e^{\mathsf T} \in \mathbb{F}_2^r$ where $e \leftarrow W_{n, t}$ is uniform, output any vector $e' \in W_{n, t}$ such that $H (e')^{\mathsf T} = s$.
- **Decision Syndrome Decoding** ($\mathrm{DSD}(n, k, t)$): distinguish the distribution $(H, H e^{\mathsf T})$ from $(H, u)$ where $u \leftarrow \mathbb{F}_2^r$ is uniform and independent of $H$.
- **Goppa Code Indistinguishability**: for parameter families $(n(\lambda), m(\lambda), t(\lambda))$ with $r = m t < n$, distinguish the scrambled (or systematic) parity-check matrix of a uniformly random irreducible binary Goppa code $\Gamma(L, g)$ from a uniformly random full-rank binary parity-check matrix of the same dimensions.

The worst-case decision problem "given $H$, a syndrome $s$ and a weight bound $w$, is there an $e$ of Hamming weight at most $w$ with $H e^{\mathsf T} = s$?" is NP-complete (Berlekamp–McEliece–van Tilborg, 1978, Theorem 1; see [decoding of linear codes is NP-complete](../../../../../../TheoryOfComputation/np-hard-problems-beyond-graphs/algebra-lattices-and-coding-hardness/coding-theoretic-problems-for-linear-codes/decoding-of-linear-codes/decoding-of-linear-codes-is-np-complete.md)); it is not the average-case problem $\mathrm{DSD}$ above; cryptographic assumptions posit that $\mathrm{SD}(n, k, t)$ and Goppa indistinguishability are hard on average for polynomial-time (classical or quantum) adversaries in the cryptographically relevant weight regime.

## Depends on

- [Syndrome decoding](../../../../../../InformationTheory/error-correcting-codes/linear-codes/syndrome-decode.md)
- [Binary syndrome decoding gap hardness](../../../../../../TheoryOfComputation/randomized-counting-and-interactive-complexity/pcp-and-hardness-of-approximation/closest-vector-and-decoding-gaps/binary-syndrome-decoding-gap-hardness.md)
- [Binary Goppa codes](binary-goppa-codes.md)

## Proof depends on

- [Syndrome decoding](../../../../../../InformationTheory/error-correcting-codes/linear-codes/syndrome-decode.md)
- [Binary syndrome decoding gap hardness](../../../../../../TheoryOfComputation/randomized-counting-and-interactive-complexity/pcp-and-hardness-of-approximation/closest-vector-and-decoding-gaps/binary-syndrome-decoding-gap-hardness.md)
- [Binary Goppa codes](binary-goppa-codes.md)

## Sources

- E. R. Berlekamp, R. J. McEliece, and H. C. A. van Tilborg, "On the inherent intractability of certain coding problems", *IEEE Transactions on Information Theory* 24(3), 1978, Theorem 1 ([DOI 10.1109/tit.1978.1055873](https://doi.org/10.1109/tit.1978.1055873)).
- R. Overbeck and N. Sendrier, "Code-based cryptography", in *Post-Quantum Cryptography*, Springer, 2009, Chapter 4, Sections 1 and 4 ([DOI 10.1007/978-3-540-88702-7_4](https://doi.org/10.1007/978-3-540-88702-7_4)).
