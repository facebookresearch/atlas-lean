# NIMFA equations and their spectral epidemic threshold

**Setting.** Let $G$ be a connected simple undirected graph on $N \ge 2$ nodes with symmetric adjacency matrix $A = (a_{ij})$, $a_{ij} \in \{0, 1\}$, let each infected node infect each neighbour at rate $\beta > 0$ and recover at rate $\delta > 0$, and write $\tau = \beta/\delta$ for the effective infection rate. The NIMFA system is the network Levins model with colonization matrix $\beta A$ and extinction rate $\delta$ at every node,

$$\frac{dv_i}{dt} = -\delta\, v_i + \beta\,(1 - v_i) \sum_{j=1}^{N} a_{ij} v_j, \qquad i = 1, \dots, N,$$

whose solutions are defined for all $t \ge 0$. Let $\lambda_1$ be the spectral radius of $A$.

**Theorem.** $\lambda_1 > 0$ is an eigenvalue of $A$, and every eigenvalue of $A$ has real part at most $\lambda_1$. The colonization matrix $\beta A$ is irreducible, and the persistence number (basic reproduction number) of the network Levins model with colonization matrix $\beta A$ and extinction rates $\delta$ is $R_0 = \tau\lambda_1$. For a $k$-regular graph, $\lambda_1 = k$.

## Remarks

The source's claims beyond the statement above. Prasse and Van Mieghem write: "For NIMFA (1), the basic reproduction number $R_0$ follows (Van den Driessche and Watmough 2002) as $R_0 = \rho(S^{-1}B)$, where $\rho(M)$ denotes the spectral radius of a square matrix $M$." and "Lajmanovich and Yorke (1976) showed that there is a phase transition at the epidemic threshold criterion $R_0 = 1$: If $R_0 \le 1$, then the only equilibrium of NIMFA (1) is the origin, which is globally asymptotically stable." (Section 1, p. 1301).

## Informally uses

- [NIMFA equations and their steady states](nimfa-equations.md)
- [Lajmanovich–Yorke die-out theorem](../../../sir-seir-and-sis-models/multigroup-sis-epidemic-threshold/tendsto-zero-of-persistence-number-le-on.md)
- [Lajmanovich–Yorke endemic theorem](../../../sir-seir-and-sis-models/multigroup-sis-epidemic-threshold/exists-endemic-of-one-lt-persistence-num.md)

## Sources

- B. Prasse and P. Van Mieghem, "Time-dependent solution of the NIMFA equations around the epidemic threshold", Journal of Mathematical Biology 81 (2020) 1299–1355, Section 1 (NIMFA (1) and (4), Definitions 1 and 2, and $R_0 = \rho(S^{-1}B)$), <https://doi.org/10.1007/s00285-020-01542-6> (PMC7716943).
