# Half-line integral equation for a stable graph

Fix integers $n,m\ge1$, a nonempty parameter set $D\subseteq\mathbb R^m$ and a closed ball $V=\{v\in\mathbb R^n:\|v\|\le\delta\}$ with $\delta>0$. For each $p\in D$ let $B_p$ be a real $n\times n$ matrix with no eigenvalue on the imaginary axis. Let $S_p$ project onto the sum of its generalized eigenspaces with negative real part along the sum for positive real part, using the corresponding real subspaces. Prescribe $b_p\in\operatorname{im} S_p$ and a continuous remainder $G_p:[0,\infty)\times V\to\mathbb R^n$ with $G_p(s,0)=0$.

For a continuous curve $z:[0,\infty)\to V$ the **half-line graph equation** is $z(t)=(K_pz)(t)$ for every $t\ge0$, where

$$
\begin{aligned}
(K_pz)(t)={}&e^{tB_p}b_p
 +\int_0^t e^{(t-s)B_p} S_p G_p(s,z(s))\,ds\\
 &-\int_t^\infty e^{(t-s)B_p}(I-S_p)G_p(s,z(s))\,ds .
\end{aligned}
$$

Here $I$ is the identity and the tail integral must converge absolutely. For a solution $z$, the graph correction is the complementary component $(I-S_p)z(0)$. The prescribed datum $b_p$ is the stable component, not the full initial state.

## Depends on

- [Euclidean state space](../e.md)
- [Complex eigenvalues of a real linear map](../complex-eigenvalues.md)
- [Spectral projector onto a generalized eigenspace](../../../../Analysis/numerical-analysis/numerical-linear-algebra/eigenvalue-error-bounds/projector.md): the sum defining $S_p$ uses the sign of the real part for the generator, not the modulus test for a return map.
- [Flow of a bounded linear operator](../../../../Analysis/ordinary-differential-equations/one-parameter-groups-of-matrices/linear-flow.md)
- [Continuous map between topological spaces](../../../../Topology/topological-spaces/continuous-map.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md): integrate with respect to Lebesgue measure on the indicated intervals.

## Sources

- Gerald Teschl, *Ordinary Differential Equations and Dynamical Systems*, AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version, [§9.1, (9.2), p. 253](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=264), and [§9.2, (9.11)–(9.15), pp. 256–257, and the definition of the graph function in the proof of Theorem 9.3, p. 258](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=267). For dependence on time and parameters see [§12.3, (12.13)–(12.15) and the proof of Theorem 12.8, pp. 319–320](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=330), and [§9.2, (9.28)–(9.29), p. 260](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=271).
