# Counter and transition relation for GR(1) extraction

Take the game of a reactive design and the stored sets of the GR(1) iteration, with $m\ge 1$ environment tests $P_i$ and $n\ge 1$ system tests $Q_j$. The construction of Piterman, Pnueli and Sa'ar adds an internal output counter $j\in\{1,\ldots,n\}$. Its initial states are $(u,1)$ with $u$ satisfying the game's initial test $\Theta$. There are no fairness requirements.

Let $u,v$ range over game states and $j,k$ over counter values. A transition from $(u,j)$ to $(v,k)$ is allowed exactly when $v$ is a successor of $u$ under both game transition tests and at least one of these clauses holds:

1. $u\in Z\cap Q_j$, $v\in Z$ and $k=1+(j\bmod n)$.
2. $k=j$ and the least stored rank $r$ with $u\in Y_{j,r}$ exists and exceeds $1$, with $v\in Y_{j,l}$ for some $1\le l<r$.
3. $k=j$ and the lexicographically least stored pair $(r,i)$ with $u\in X_{j,r,i}$ exists and has $r>1$, with $u\notin P_i$ and $v\in X_{j,r,i}$.

Here $Z$ is the final outer set, $Y_{j,r}$ the stored union at rank $r$ for system test $j$, and $X_{j,r,i}$ the stored set for environment test $i$ at that rank. For fixed $j$, ranks range from $1$ to $R_j$ and assumption indices from $1$ to $m$; pairs are ordered first by rank and then by assumption index.

## Depends on

- [Assume–guarantee specifications for reactive designs](reactive-design-specification.md)
- [From a reactive design specification to game data](reactive-design-game-translation.md)
- [Stored sets in the GR(1) iteration](stored-gr1-iterates.md)

## Proof depends on

None.

## Sources

- N. Piterman, A. Pnueli and Y. Sa'ar, [*Synthesis of Reactive(1) Designs*](https://www.cse.chalmers.se/~piterman/publications/2006/PPS06.pdf), VMCAI 2006, author copy, §3.2, Figure 1, PDF p. 8 (indices), and §4, PDF pp. 8–9 (counter, initial states and the three displayed transition clauses). [Springer edition](https://doi.org/10.1007/11609773_24), LNCS 3855, pp. 364–380 (not read; unverified).
