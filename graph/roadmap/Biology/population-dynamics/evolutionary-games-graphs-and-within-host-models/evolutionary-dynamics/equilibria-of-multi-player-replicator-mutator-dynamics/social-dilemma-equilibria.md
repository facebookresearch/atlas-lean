# The equilibrium condition for a two-player social dilemma

For real $T,S,q$, take the payoff and mutation matrices

$$\begin{pmatrix}1&S\\ T&0\end{pmatrix},\qquad
\begin{pmatrix}1-q&q\\q&1-q\end{pmatrix}.$$

A real number $x$ is an [equilibrium](../equilibria.md) of the two-strategy
game at frequencies $(x,1-x)$ if and only if $x\in[0,1]$ and $x h(x)=0$,
where

$$h(x)=(T+S-1)x^2+\big(1-T-2S+q(S-1-T)\big)x+S+q(T-S).$$

## Sources

- Manh Hong Duong and The Anh Han, *On equilibrium properties of the replicator–mutator equation in deterministic and random games*, arXiv:1904.09805v2 (2019), published in [*Dynamic Games and Applications* 10, 641–663](https://doi.org/10.1007/s13235-019-00338-8), Section 2.2, equations (8)–(9) (not read; unverified)
