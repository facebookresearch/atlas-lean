# Type of the common ancestor under selection and mutation

This node covers the type of the common ancestor in a two-type Wright–Fisher diffusion with directional
selection and two-way mutation. Given today's frequency $x$ of the beneficial type, let $h(x)$ be the
probability that the individual whose progeny eventually takes over the population is of the beneficial
type. Fearnhead (2002) and Taylor (2007) obtained a series representation of $h(x)$; Lenz, Kluth, Baake
and Wakolbinger (2015) construct a pruned lookdown version of the ancestral selection graph that gives
the coefficients of this series a probabilistic meaning, and Baake, Lenz and Wakolbinger (2016) extend
the representation, in terms of the equilibrium tail probabilities of the line-counting process of the
graph, to $\Lambda$-Wright–Fisher populations.

## Expansion

- Define the pruned lookdown ancestral selection graph: the equilibrium lookdown ancestral selection graph marked with mutation events, in which, working backwards, a line hit by a deleterious mutation is erased unless it is the immune line, the immune line hit by a deleterious mutation is moved to the top level, and a beneficial mutation at level $\ell$ erases every line above level $\ell$ and makes the line at level $\ell$ the immune line (Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.1, pp. 11–13).
- Define its line-counting process $(L_r)_{r\in\mathbb R}$: $L_r$ is the number of lines of the pruned graph at backward time $r$, which is the level of its top line (Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.2, p. 13).
- Prove that $(L_r)$ evolves as a Markov chain on $\mathbb N$ with jump rates $q_L(n,n-1)=n(n-1)+(n-1)\theta\nu_1+\theta\nu_0$, $q_L(n,n+1)=n\sigma$ and $q_L(n,n-\ell)=\theta\nu_0$ for $2\le\ell<n$ (Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.2, equation (9), p. 13).
- Prove that the line-counting process of the pruned graph is dominated by that of the unpruned equilibrium ancestral selection graph, $L_r\le K_r$ for all $r$ (stated without proof in Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.2, Remark 3, p. 13).
- Prove that the jump rates $q_L$ have a unique equilibrium distribution $\rho$, so that $\rho_n=\mathbb P(L_0=n)$ for the time-stationary process (stated without proof in Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.2, equations (10)–(11), p. 14).
- Prove that, for almost every realisation of the pruned equilibrium graph with types assigned at time $0$, the immortal line is of type $1$ at time $0$ if and only if all lines at time $0$ are assigned type $1$ (Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.3, Theorem 4, p. 14).
- Define the type assignment at time $0$: given the frequency $x$ of the beneficial type at time $0$, each line of the time-stationary pruned graph at time $0$ independently receives type $0$ (beneficial) with probability $x$ and type $1$ otherwise, independently of the graph; write $I_k$ for the type at level $k\in\{1,\dots,L_0\}$ (Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.4, proof of Theorem 5, p. 15).
- Prove that the common ancestor at time $0$ is of the beneficial type exactly when $I_k=0$ for some $k\le L_0$ (Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.4, proof of Theorem 5, p. 15).
- Prove that, decomposing according to the lowest level of type $0$, $h(x)=\sum_{n\ge1}\mathbb P(I_n=0,\ I_k=1\text{ for all }k<n,\ L_0\ge n)=\sum_{n\ge1}\mathbb P(I_n=0,\ I_k=1\text{ for all }k<n)\,\mathbb P(L_0\ge n)$ (Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.4, proof of Theorem 5, equation (13), p. 15).
- Prove that the tail probabilities $\alpha_n=\mathbb P(L_0>n)$ satisfy $(n+1+\theta\nu_1)\alpha_{n+1}-(n+1+\sigma+\theta)\alpha_n+\sigma\alpha_{n-1}=0$ for $n\ge1$ (Lenz, Kluth, Baake and Wakolbinger, 2015, arXiv:1409.0642v2, §5.4, Proposition 6, pp. 15–16).

## Sources

- U. Lenz, S. Kluth, E. Baake and A. Wakolbinger, "Looking down in the ancestral selection graph: a
  probabilistic approach to the common ancestor type distribution", Theoretical Population Biology 103
  (2015), 27–37, <https://doi.org/10.1016/j.tpb.2015.01.005>.
- E. Baake, U. Lenz and A. Wakolbinger, "The common ancestor type distribution of a Λ-Wright–Fisher
  process with selection and mutation", Electronic Communications in Probability 21 (2016),
  <https://doi.org/10.1214/16-ECP16>.
- arXiv:1409.0642v2 (2015), read; published as U. Lenz, S. Kluth, E. Baake and A. Wakolbinger, Theoretical Population Biology 103 (2015), 27–37.
