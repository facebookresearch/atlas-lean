# Stored sets in the GR(1) iteration

Consider the game translation for a reactive design. Write $P_1,\ldots,P_m$ and $Q_1,\ldots,Q_n$ for the state sets of its environment and system recurrence tests, respectively, with $m,n\ge 1$. Let $\Sigma$ be the state set and $C$ the controllable predecessor for the two transition tests.

The iteration in Figure 1 of Piterman, Pnueli and Sa'ar stores sets as follows. Start with $Z=\Sigma$. A sweep visits $j=1,\ldots,n$ in order. At each $j$, start with $Y_0=\varnothing$. For $r=1,2,\ldots$ set

$$
D_r=(Q_j\cap C(Z))\cup C(Y_{r-1}).
$$

For each $i=1,\ldots,m$, start with $U_0=Z$ and iterate

$$
U_{t+1}=D_r\cup ((\Sigma\setminus P_i)\cap C(U_t))
$$

from $t=0$ until successive sets agree. Store that common value as $X_{j,r,i}$. Store $Y_{j,r}=Y_r=\bigcup_{i=1}^m X_{j,r,i}$. At the first $r$ with $Y_r=Y_{r-1}$, record $R_j=r$ and replace $Z$ by $Y_r$ before proceeding to the next index.

Repeat sweeps until the value of $Z$ at the end of a sweep equals its value at the start of that sweep. The data recorded for extraction when this test succeeds are the final $Z$ and the last sweep's $R_j$, $Y_{j,r}$ and $X_{j,r,i}$ for $1\le r\le R_j$.

## Depends on

- [Assume–guarantee specifications for reactive designs](reactive-design-specification.md)
- [From a reactive design specification to game data](reactive-design-game-translation.md)
- [GR(1) condition on a sequence of states](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/gr1-holds.md)
- [Controllable predecessor of a game structure](../../../../TheoryOfComputation/omega-automata-and-games/reactive-synthesis/cpre.md)

## Proof depends on

None.

## Sources

- N. Piterman, A. Pnueli and Y. Sa'ar, [*Synthesis of Reactive(1) Designs*](https://www.cse.chalmers.se/~piterman/publications/2006/PPS06.pdf), VMCAI 2006, author copy, §3.1, PDF p. 6 (predecessor), §3.2, PDF pp. 7–8 (loop initialisation, stopping tests and Figure 1), and §4, PDF pp. 8–9 (sets used in extraction). [Springer edition](https://doi.org/10.1007/11609773_24), LNCS 3855, pp. 364–380 (not read; unverified).
