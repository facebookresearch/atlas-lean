# Pass–Seeman–Shelat: Nakamoto's blockchain protocol with $\Delta$-bounded message delays

In the random oracle model with message delays bounded by Δ ≥ 1 rounds and mining hardness 0 < p < 1, Nakamoto's protocol has chain growth and chain quality governed by the delay-discounted honest mining rate, and it is consistent whenever α(1 − 2(Δ + 1)α) exceeds the adversary's mining rate by a constant factor.

**Theorem (Pass, Seeman and Shelat, 2017).** Consider Nakamoto's protocol with mining hardness $p$, with puzzles modeled by a random oracle, executed by $n \ge 1$ players in rounds, with $0 < p < 1$, $0 \le \rho < 1$ and integer delay bound $\Delta \ge 1$. In each round every player makes one oracle query, honest players querying in parallel, while the adversary controls at most $\rho n$ players, which it may corrupt adaptively, and makes $\rho n$ queries in sequence; the adversary and the environment are non-uniform probabilistic polynomial-time algorithms, the environment may spawn new players, and the adversary must deliver every message of an honest player within $\Delta$ rounds. Let

$$
\alpha = 1 - (1 - p)^{(1 - \rho)n}, \qquad \beta = \rho n p, \qquad \gamma = \frac{\alpha}{1 + \Delta\alpha},
$$

so that $\alpha$ is the probability that some honest player mines a block in a round and $\beta$ is the expected number of blocks the adversary mines in a round. Each property below holds, for an execution whose length is polynomial in the security parameter $\kappa$, for some constant $c$ and negligible functions $\varepsilon_1, \varepsilon_2$ (which depend on $\delta$ and on the parameters $p, n, \rho, \Delta$, and on $\lambda$ for consistency), with probability at least $1 - \varepsilon_1(\kappa) - \varepsilon_2(T)$ for every security parameter $\kappa$ and every integer $T \ge c \log \kappa$:

- (chain growth) for every $\delta \in (0, 1)$, with $g = (1 - \delta)\gamma > 0$ and every integer $t \ge T/g$: the chain of a player honest at a round $r' \ge r + \Delta$ is at least as long as the chain of a player honest at round $r$, and every chain held by an honest player at round $r + t$ is at least $T$ records longer than every chain held by an honest player at round $r$;
- (chain quality) for every $\delta > 0$ with $(1 + \delta)\beta < \gamma$, among any $T$ consecutive records in the chain of an honest player, a fraction at least $1 - (1 + \delta)\beta/\gamma$ were contributed by honest players;
- (consistency) if $\alpha(1 - 2(\Delta + 1)\alpha) \ge \lambda\beta$ for some constant $\lambda > 1$, then for all rounds $r \le r'$ and honest players $i, j$, the chain of $i$ at round $r$ with its last $T$ records removed is a prefix of the chain of $j$ at round $r'$.

In particular, if $0 < \rho < 1/2$, then for every $n$ and $\Delta \ge 1$ there is a $p_0 = \Theta(1/(\Delta n))$, with constants depending on $\rho$, such that for every $0 < p \le p_0$ the consistency hypothesis holds for some $\lambda > 1$ depending on $\rho$: indeed $\alpha \le (1 - \rho) n p$, $\alpha \ge (1 - \rho)np(1 - (1 - \rho)np)$ and $\beta = \rho n p$, so $\alpha(1 - 2(\Delta + 1)\alpha) / \beta \to (1 - \rho)/\rho > 1$ as $p \Delta n \to 0$. The chain quality and chain growth guarantees in that regime are those of the general items, with their slack factors $(1 + \delta)$ and $(1 - \delta)$ and the delay discount in $\gamma$.

## Expansion

The proof first replaces the random oracle by an idealized tree functionality that records which block extends which and answers each mining query with success probability $p$, and shows that any attack against the real protocol yields one against this hybrid. Chain growth follows by tracking the honest players' chain lengths across rounds: whenever some honest player mines, all honest players learn a chain at least that long within $\Delta$ rounds, which gives the discounted rate $\gamma$. Chain quality compares the honest blocks with an upper bound on the blocks the adversary can mine in the same window. Consistency rests on *convergence opportunities*, periods of $\Delta$ silent rounds around a single honest success; under the hypothesis $\alpha(1 - 2(\Delta + 1)\alpha) \ge \lambda\beta$ such opportunities outnumber adversarial blocks in every long window, and the adversary cannot keep two honest chains apart through more convergence opportunities than it has blocks. The ledger properties of persistence and liveness follow in a black-box way from consistency, chain growth and chain quality.

Key unstated prerequisites needed before this node is ready for formalization:

- The execution model with an environment, adaptive corruption, spawning of players and $\Delta$-bounded delivery, with admissible parameter predicates.
- The random oracle model and the reduction from the real protocol to the idealized tree functionality.
- Chernoff-type concentration bounds for honest successes, convergence opportunities and adversarial blocks.
- The abstract blockchain properties: chain growth, chain quality and consistency with future self-consistency.

## Depends on

- [Garay–Kiayias–Leonardos: common prefix and chain quality of the Bitcoin backbone](garay-kiayias-leonardos-bitcoin-backbone.md)
- [The random oracle model](../../../cryptography/public-key/random-oracle-constructions/the-random-oracle-model.md)

## Proof depends on

- [Garay–Kiayias–Leonardos: common prefix and chain quality of the Bitcoin backbone](garay-kiayias-leonardos-bitcoin-backbone.md)
- [The random oracle model](../../../cryptography/public-key/random-oracle-constructions/the-random-oracle-model.md)

## Sources

- Rafael Pass, Lior Seeman and Abhi Shelat, "Analysis of the blockchain protocol in asynchronous networks", *Advances in Cryptology – EUROCRYPT 2017*, Lecture Notes in Computer Science, Springer, 2017, 643–673, [https://doi.org/10.1007/978-3-319-56614-6_22](https://doi.org/10.1007/978-3-319-56614-6_22) (main theorem on chain growth, chain quality and consistency of Nakamoto's protocol with $\Delta$-bounded delays).
- Rafael Pass, Lior Seeman and Abhi Shelat, "Analysis of the blockchain protocol in asynchronous networks", Cryptology ePrint Archive, Report 2016/454, version dated 13 September 2016, [https://eprint.iacr.org/2016/454](https://eprint.iacr.org/2016/454) (Definition 2.1 for admissible environments; Definitions 3.1, 3.2 and 3.3 for the properties; Section 4 for $\alpha$, $\beta$, $\gamma$ and Theorems 4.1, 4.2 and 4.3; Theorem 1.2 and Corollary 1.3 in Section 1.3; Section 5 for the tree functionality; Theorem 7.4 for persistence and liveness).
