# Dominant-term procedure decides termination

Consider the homogeneous loop $P_4$ with real states, $m$ strict guard rows and simultaneous updates by Jordan blocks with positive real eigenvalues. Use the ordered indices $I$ and the collected coefficients $C_{k,u}$ of [Ordered terms of a Jordan loop guard](ordered-jordan-guard-terms.md), which combine terms with the same eigenvalue and the same binomial factor before any choice is made.

Guess a dominant index for each row, that is, a map $p:\{1,\ldots,m\}\to I$. For each row $k$, impose the following linear constraints on a **single** real initial state $z$ shared by all rows:

$$
\begin{aligned}
C_{k,u}z &= 0 && (u\in I,\ u\succ p(k)),\\
C_{k,p(k)}z &> 0,\\
\mathrm{Cond}_k(z(i)) &> 0 && (0\le i\le \Pi_2(p(k))).
\end{aligned}
$$

Here $C_{k,u}z$ is the coefficient at index $u$, and $\mathrm{Cond}_k(z(i))$ is the value of row $k$ after $i$ updates from $z$. For $p(k)=(\ell,j)$ the prefix includes both iteration $0$ and iteration $j$. The procedure reports nontermination if some guess gives a feasible system over $\mathbb R$, and termination otherwise. By convention an empty row set has one empty guess and no constraints; if there are rows but $I$ is empty there is no guess.

The procedure reports nontermination if and only if there exists a real initial state from which every guard row stays strictly positive at every iteration $i\ge 0$.

## Depends on

- [Ordered terms of a Jordan loop guard](ordered-jordan-guard-terms.md)
- [Runs Forever](runs-forever.md)
- [Nonterminating](nonterminating.md)

## Proof depends on

- [Guard expansion for positive Jordan blocks](positive-jordan-guard-expansion.md)

## Expansion

Supply a proof of both directions of the equivalence above (Tiwari's Lemma 2) for the stated prefix test. The source gives no proof. The equivalence concerns existence of an infinite run, not whether the particular feasible $z$ itself runs forever.

## Sources

- A. Tiwari, [*Termination of Linear Programs*](https://www.csl.sri.com/users/tiwari/papers/cav04.pdf), CAV 2004, LNCS 3114, pp. 70–82, author's copy, §2 (PDF p. 3) for real inputs and simultaneous updates; §4 (PDF pp. 8–9) for $P_4$, steps (1)–(3) and Lemma 2, stated without proof. The inclusive upper bound follows step (2). Theorem 4 (PDF p. 9) uses this test for the homogeneous case.
