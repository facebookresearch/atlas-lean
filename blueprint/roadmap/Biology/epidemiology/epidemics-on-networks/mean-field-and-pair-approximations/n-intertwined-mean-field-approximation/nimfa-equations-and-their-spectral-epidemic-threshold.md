# NIMFA equations and their spectral epidemic threshold

**Setting.** Let $G$ be a connected undirected graph on $N \ge 2$ nodes with symmetric adjacency matrix $A = (a_{ij})$, $a_{ij} \in \{0, 1\}$, let each infected node infect each neighbour at rate $\beta > 0$ and recover at rate $\delta > 0$, and write $\tau = \beta/\delta$ for the effective infection rate. The NIMFA system is the network Levins model with colonization matrix $\beta A$ and extinction rate $\delta$ at every node,

$$\frac{dv_i}{dt} = -\delta\, v_i + \beta\,(1 - v_i) \sum_{j=1}^{N} a_{ij} v_j, \qquad i = 1, \dots, N,$$

whose solutions are defined for all $t \ge 0$. Let $\lambda_1$ be the spectral radius of $A$ and $\tau_c^{(1)} = 1/\lambda_1$ the NIMFA epidemic threshold.

**Theorem.** $\lambda_1 > 0$ is an eigenvalue of $A$, and every eigenvalue of $A$ has real part at most $\lambda_1$. Moreover:

- If $\tau \le \tau_c^{(1)}$, the origin is the only steady state in $[0, 1]^N$, and every solution with $v(0) \in [0, 1]^N$ converges to $0$. This is the Lajmanovich–Yorke die-out theorem for the multigroup SIS model with contact matrix $\beta A$ and recovery rates $\delta$, whose persistence number is $\tau\lambda_1$.
- If $\tau > \tau_c^{(1)}$, there is a unique steady state $v_\infty \in (0, 1)^N$, and every solution with $v(0) \in [0, 1]^N \setminus \{0\}$ converges to it. The origin is unstable, even relative to the cube: there is $\varepsilon > 0$ such that solutions starting in $[0, 1]^N \setminus \{0\}$ arbitrarily close to $0$ reach distance at least $\varepsilon$ from it. This specializes the Lajmanovich–Yorke endemic theorem in the same way.

For a $k$-regular graph $\lambda_1 = k$ and $v_{\infty, i} = 1 - 1/(\tau k)$ for all $i$, the homogeneous mean-field SIS result.

## Expansion

The linearization at the origin is $\dot v = (\beta A - \delta I) v$, whose largest eigenvalue $\beta\lambda_1 - \delta$ changes sign at $\tau = 1/\lambda_1$; the Perron–Frobenius eigenvector of $A$ is positive, so above threshold the instability points into the interior of the cube. Below threshold, $\dot v \le (\beta A - \delta I) v$ componentwise on $[0, 1]^N$ and comparison with the linear system gives decay. Above threshold, the vector field is cooperative (off-diagonal Jacobian entries $\beta(1 - v_i) a_{ij} \ge 0$) and the right-hand side is strictly concave along rays, which yields uniqueness and global attractivity of the interior equilibrium (the Lajmanovich–Yorke theorem for multigroup SIS models).

## Informally uses

- [NIMFA equations and their steady states](nimfa-equations.md)
- [Lajmanovich–Yorke die-out theorem](../../../sir-seir-and-sis-models/multigroup-sis-epidemic-threshold/tendsto-zero-of-persistence-number-le-on.md)
- [Lajmanovich–Yorke endemic theorem](../../../sir-seir-and-sis-models/multigroup-sis-epidemic-threshold/exists-endemic-of-one-lt-persistence-num.md)

## Sources

- B. Prasse, P. Van Mieghem, "Time-dependent solution of the NIMFA equations around the epidemic threshold", Journal of Mathematical Biology (2020), <https://doi.org/10.1007/s00285-020-01542-6> (PMC7716943).
- P. Van Mieghem, J. Omic, R. Kooij, "Virus spread in networks", IEEE/ACM Transactions on Networking 17 (2009) 1–14.
- A. Lajmanovich, J. A. Yorke, "A deterministic model for gonorrhea in a nonhomogeneous population", Mathematical Biosciences 28 (1976) 221–236.
