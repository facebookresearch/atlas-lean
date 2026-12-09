# Bennett–Gill random oracle separation ($\mathrm{P}^A \ne \mathrm{NP}^A$ with probability $1$)

Relative to a uniformly random oracle `$A \subseteq \{0,1\}^*$` (independent fair Boolean membership bits indexed by all finite bitstrings), `$\mathrm{P}^A \ne \mathrm{NP}^A$` holds with probability `$1$` (almost everywhere for this product measure), established by a linear-query witness language against a countable union bound over polynomial-time oracle machines.

## Statement

Equip the set $\{0,1\}^{\{0,1\}^*}$ of all oracles with the uniform product probability measure (each string $w \in \{0,1\}^*$ is placed in $A$ independently with probability $1/2$). Then

$$
\Pr_A\bigl[\mathrm{P}^A \ne \mathrm{NP}^A\bigr] = 1.
$$

By contrast, Chang et al. proved $\Pr_A[\mathrm{IP}^A \ne \mathrm{PSPACE}^A] = 1$ despite $\mathrm{IP} = \mathrm{PSPACE}$, showing that measure-$1$ oracle separations do not imply unrelativized separations.

## Proof

Fix an injective pairing $\langle x, y, j \rangle$ into $\{0,1\}^*$ and define the test language

$$
L(A) = \bigl\{x \in \{0,1\}^* : \exists y \in \{0,1\}^{|x|},\; \forall j \in \{1, \dots, |x|\},\; A(\langle x, y, j \rangle) = 1\bigr\}.
$$

Clearly $L(A) \in \mathrm{NP}^A$ for every oracle $A$. On an input $x$ of length $n \ge 1$, each witness $y \in \{0,1\}^n$ makes $n$ distinct queries and qualifies independently with probability $2^{-n}$, so $\Pr_A[x \in L(A)] = 1 - (1 - 2^{-n})^{2^n} \to 1 - e^{-1}$. Any fixed deterministic polynomial-time oracle machine $M$ makes at most $q(n) = \mathrm{poly}(n)$ queries on $x$, leaving at least $2^n - q(n)$ candidate blocks completely unqueried; hence $M^A(x)$ disagrees with $L(A)(x)$ with probability at least $\min(e^{-1}, 1 - e^{-1}) - o(1) > 1/3$ for sufficiently large $n$. Testing $M^A$ across $n$ distinct length-$n$ inputs with disjoint query blocks forces $\Pr_A[M^A \text{ decides } L(A)] = 0$, and a countable union bound over all polynomial-time oracle machines $M$ gives $\Pr_A[L(A) \in \mathrm{P}^A] = 0$.

## Expansion

Statement prerequisites:

- [Baker-Gill-Solovay: oracles separate and collapse P vs NP](../relativization-and-oracle-separations/baker-gill-solovay.md)

Proof prerequisites:

- [Baker-Gill-Solovay: oracles separate and collapse P vs NP](../relativization-and-oracle-separations/baker-gill-solovay.md)

## Background

- [IP = PSPACE (Shamir)](../../randomized-and-quantum-complexity/ip-eq-pspace.md): Unrelativized $\mathrm{IP} = \mathrm{PSPACE}$ contrasts with random-oracle separations.

## Sources

- C. H. Bennett and J. Gill, "Relative to a random oracle $A$, $\mathrm{P}^A \ne \mathrm{NP}^A \ne \mathrm{coNP}^A$ with probability 1", *SIAM Journal on Computing* 10(1):96–113, 1981, Theorem 1, [https://doi.org/10.1137/0210008](https://doi.org/10.1137/0210008).
- R. Chang, B. Chor, O. Goldreich, J. Hartmanis, J. Håstad, D. Ranjan, and P. Rohatgi, "The random oracle hypothesis is false", *Journal of Computer and System Sciences* 49(1):24–39, 1994, [https://doi.org/10.1016/S0022-0000(05)80084-4](https://doi.org/10.1016/S0022-0000(05)80084-4).
