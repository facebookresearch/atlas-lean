# Complexity distinguisher for a circuit class

Let $C$ be a Boolean circuit class and $s,T:\mathbb N\to\mathbb N$. A complexity distinguisher for $C[s]$ in time $T$ is a randomized oracle algorithm $D$ that, on unary input $1^n$, returns a bit within $T(n)$ steps for every choice of coins and every oracle $g:\{0,1\}^n\to\{0,1\}$. A query at $x$ returns $g(x)$.

For all sufficiently large $n$, it meets the two requirements

$$
\Pr_D[D^g(1^n)=1]\le \tfrac13 \quad\text{for each }g\in C_n[s(n)],
$$

$$
\Pr_{G,D}[D^G(1^n)=1]\ge \tfrac23,
$$

where $G$ is sampled uniformly from all Boolean functions on $n$ bits, independently of the coins of $D$. The second bound averages over functions, not just over the coins for a fixed function.

## Depends on

- [Circuit classes with a wire bound for learning](wire-bounded-circuit-classes.md)
- [Adaptive oracle algorithms](../../../cryptography/security-games/oracle-algorithms/oracle-comp.md)
- [Worst-case running time](../../../cryptography/security-games/asymptotic-security/runs-in-time.md)
- [Random world of the PRF experiment](../../../cryptography/symmetric-key/pseudorandom-functions/prf-rand.md)
- [Winning probability of a game](../../../cryptography/security-games/games-and-advantages/win-prob.md)
- [The law of the random tape](../../../cryptography/security-games/asymptotic-security/tape-law.md)

## Proof depends on

None.

## Sources

- S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), Foundations and Trends in Theoretical Computer Science 7, December 2012 version, §2.2.1–2.2.2, pp. 17–18 (independent coins and worst-case time).

- I. C. Oliveira and R. Santhanam, [*Conspiracies Between Learning Algorithms, Circuit Lower Bounds, and Pseudorandomness*](https://drops.dagstuhl.de/storage/00lipics/lipics-vol079-ccc2017/LIPIcs.CCC.2017.18/LIPIcs.CCC.2017.18.pdf), CCC 2017, LIPIcs 79, article 18, §2.1, p. 18:14 (uniform functions), and §2.4, Definition 17, p. 18:18 (the two probability bounds).
