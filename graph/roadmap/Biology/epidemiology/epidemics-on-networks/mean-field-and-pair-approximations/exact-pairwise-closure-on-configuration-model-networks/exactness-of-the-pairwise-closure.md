# Exactness of the pairwise closure on configuration-model networks

**Setting.** A Markovian SIR epidemic runs on a uniformly random configuration-model graph with $N$ vertices, built by pairing half-edges uniformly at random, along a sequence of degree sequences with $N \to \infty$, at least one vertex and an even number of half-edges, whose empirical degree law converges to a probability law $(p_k)$ with generating function $\psi$ and whose mean squared degree converges to $\sum_k k^2 p_k$; the mean degree $\psi'(1)$ is positive. Initially each vertex is independently susceptible with probability $s_0 \in (0,1)$ and otherwise infectious. Transmission occurs across each $S$–$I$ edge at rate $\beta > 0$ and infectives recover at rate $\gamma > 0$. Write $[A]$ for the number of nodes in state $A$, $[AB]$ for the number of (ordered) $A$–$B$ edges and $[ABC]$ for the number of connected $A$–$B$–$C$ triples. The (unclosed) pairwise equations are

$$\dot{[S]} = -\beta[SI], \qquad \dot{[SI]} = \beta([SSI] - [ISI]) - (\beta+\gamma)[SI], \qquad \dot{[SS]} = -2\beta[SSI],$$

and the closure under study, for $A \in \{S, I\}$ and a constant $\kappa \ge 0$, is

$$[ASI] \simeq \kappa\,\frac{[AS][SI]}{[S]}.$$

**Theorem.** Assume either $\psi(0) > 0$, $\psi'(0) > 0$ and $\psi''(1) < \infty$, or $\psi(u) = u^n$. The closure is exact, meaning both sides divided by $N$ agree as $N \to \infty$ (uniformly in probability on finite time intervals), if and only if the degree distribution is [Poisson-type](poisson-type-degree-distributions.md). In that case $\kappa = (n-1)/n$ for $\mathrm{Bin}(n,p)$ (including $n$-regular, and $\kappa = 0$ for $n = 1$, where there are no triples), $\kappa = 1$ for $\mathrm{Poi}(\lambda)$, and $\kappa = (r+1)/r$ for $\mathrm{NB}(r,p)$, and the closed pairwise system is equivalent to the edge-based (Volz) and dynamic survival analysis limits of the epidemic. Theorem 2 uses the family with $\kappa>0$ in (19); we include $\mathrm{Bin}(1,p)$ because degrees at most one give no connected triples, so $[ASI]\equiv0$ and the closure holds with $\kappa=0$.

## Remarks

The source's claims beyond the statement above. Kiss, Kenah and Rempała (2023), Sect. 2: the epidemic starts from *m* infectious individuals, chosen randomly among the whole population; each node gets a number of half-edges drawn from a prescribed degree distribution $(p_k)$, and the half-edges are then joined into edges by a uniformly random matching. Sect. 3.3: they take exactness in the sense of Jacobsen et al. (2018), equivalently of Janson et al. (2014).

## Sources

- I. Z. Kiss, E. Kenah, G. A. Rempała, "Necessary and sufficient conditions for exact closures of epidemic equations on configuration model networks", Journal of Mathematical Biology (2023), Eqs. (4), (10)–(17), (24), Table 2, Theorem 2 and Lemma 1, <https://doi.org/10.1007/s00285-023-01967-9>, PMCID PMC10397147.
