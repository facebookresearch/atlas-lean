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

Proof prerequisites for Tiwari's Lemma 2:

- **Dominance.** Write $w_{(\ell,j)}=w_{\ell j}$. After collecting ties, let $v=(\ell,j)$ be the greatest index with $C_{k,v}z\ne 0$ in row $k$. For each $u\prec v$, show that $w_u(i)/w_v(i)\to 0$ as $i\to\infty$, accounting for the fixed positive multiplier $\lambda_\ell^{-(j-1)}$ in $w_v$ relative to the survey's factor. Divide the finite guard expansion by $w_v(i)>0$ for $i\ge j-1$ to show that the row eventually has the sign of $C_{k,v}z$. For an infinite run, exclude the case of all coefficients vanishing and justify the choice $p(k)=v$, including the prefix constraints.
- **Orbit tail.** For a feasible $z$, obtain a threshold $N_k$ such that row $k$ is strictly positive for all $i\ge N_k$. Take $N=\max(\{0\}\cup\{N_k:1\le k\le m\})$ and show that starting at $z(N)$ gives an infinite run. Use the iterates of the update regardless of intervening guard failures: the prefix test does not require $z$ itself to run forever.

## Sources

- A. Tiwari, [*Termination of Linear Programs*](https://www.csl.sri.com/users/tiwari/papers/cav04.pdf), CAV 2004, LNCS 3114, pp. 70–82, author's copy, §2 (PDF p. 3) for real inputs and simultaneous updates; §4 (PDF pp. 8–9) for $P_4$, steps (1)–(3) and Lemma 2, stated without proof. The inclusive upper bound follows step (2). Theorem 4 (PDF p. 9) uses this test for the homogeneous case. The proof sketch of Lemma 1 (§3, PDF p. 7) takes a common threshold and restarts from the corresponding iterate.
- A. M. Ben-Amram, S. Genaim, J. Ouaknine and J. Worrell, [*Termination Analysis of Linear-Constraint Programs*](https://arxiv.org/pdf/2509.06752v3), arXiv:2509.06752v3 (2026), §3.1.1.2, pp. 23–25, for eventual nontermination, the factor order and the sign argument in Proposition 3.2, (3.6)–(3.7); §3.1.3, pp. 31–32, for multiple guards and the note on strict inequalities. The survey uses rational loop data and factors $\binom{i}{j-1}\lambda_\ell^i$ in this notation, rather than Tiwari's $w_{\ell j}(i)$; it does not give his prefix test. The [listing](https://arxiv.org/abs/2509.06752v3) records publication in *Foundations and Trends in Programming Languages* 10(1–2), 2026, pp. 1–145, [journal edition](https://doi.org/10.1108/FTPGL-07-2025-0071) (not read; unverified).
