# Quenched spectral contagion threshold on finite networks

On a finite connected simple graph with adjacency matrix $A$ and spectral radius $\rho(A) > 0$, the quenched ($N$-intertwined) SIS system $\dot{p}_i = -\mu p_i + \beta(1 - p_i)(Ap)_i$ has globally stable inactive state $p = 0$ if $\beta / \mu \le 1 / \rho(A)$ and a unique globally attracting positive equilibrium $p^* \in (0, 1)^n$ if $\beta / \mu > 1 / \rho(A)$.

## Statement

Let $G = (V, E)$ be a finite connected undirected simple graph on $n \ge 2$ vertices with symmetric binary adjacency matrix $A \in \{0, 1\}^{n \times n}$. Because $G$ is connected and $n \ge 2$, $A$ is irreducible and nonnegative with Perron–Frobenius spectral radius $\rho(A) > 0$ and strictly positive Perron eigenvector $v \in (0, \infty)^n$ ($Av = \rho(A) v$). For rates $\beta, \mu > 0$, consider the **quenched ($N$-intertwined) SIS ODE system** on $[0, 1]^n$:

$$
\frac{dp_i}{dt} = -\mu\, p_i + \beta\, (1 - p_i) \sum_{j=1}^n A_{ij} p_j \qquad (1 \le i \le n).
$$

Put $\lambda = \beta / \mu$ and $\lambda_c^{\mathrm{QMF}} = 1 / \rho(A)$. Then $[0, 1]^n$ is forward invariant, and:

1. (**Subthreshold global extinction.**) If $\lambda \le 1 / \rho(A)$, then $p = 0$ is the unique equilibrium in $[0, 1]^n$ and every solution starting in $[0, 1]^n$ satisfies $\lim_{t \to \infty} p(t) = 0$.
2. (**Superthreshold persistence.**) If $\lambda > 1 / \rho(A)$, then $p = 0$ is unstable and there exists a unique nonzero equilibrium $p^* \in (0, 1)^n$, which is globally asymptotically stable on $[0, 1]^n \setminus \{0\}$.

Moreover, for any finite connected simple graph with maximum degree $\Delta$ and mean squared degree $\langle k^2 \rangle = \frac{1}{n}\sum_{i=1}^n d_i^2$, the spectral radius obeys $\rho(A) \ge \sqrt{\Delta}$ and $\rho(A) \ge \sqrt{\langle k^2 \rangle}$ (from the star subgraph $K_{1, \Delta}$ and the norm inequality $\|A \mathbf{1}\|_2 \le \rho(A) \|\mathbf{1}\|_2$), showing that hub localization drives $1 / \rho(A) \to 0$ whenever $\Delta \to \infty$.

## Proof idea

The vector field is cooperative (off-diagonal Jacobian entries $\beta(1 - p_i) A_{ij} \ge 0$ on $[0, 1]^n$) and strictly sublinear (for every $c \in (0, 1)$ and $p \in (0, 1]^n$, $F(cp) > c F(p)$ coordinatewise). At $p = 0$, the linearization is $J(0) = \beta A - \mu I$, whose largest real eigenvalue is $\beta \rho(A) - \mu$. For $\lambda \le 1 / \rho(A)$, the linear Lyapunov function $V(p) = v^\top p$ with $A v = \rho(A) v$ ($v > 0$) satisfies

$$
\frac{d}{dt}(v^\top p) = (\beta \rho(A) - \mu)\, v^\top p - \beta \sum_{i=1}^n v_i p_i (Ap)_i \le -\beta \sum_{i=1}^n v_i p_i (Ap)_i \le 0,
$$

and irreducibility of $A$ forces the largest invariant set in $\{p \in [0, 1]^n : \dot{V}(p) = 0\}$ to be $\{0\}$, yielding global stability by LaSalle's invariance principle. For $\lambda > 1 / \rho(A)$, Lajmanovich and Yorke's theorem for irreducible cooperative sublinear ODEs establishes existence, uniqueness, and global attraction of $p^* \in (0, 1)^n$ on $[0, 1]^n \setminus \{0\}$.

## Depends on

- [Perron–Frobenius theorem](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)

## Proof depends on

- [Perron–Frobenius theorem](../../../LinearAlgebra/special-matrices/perron-frobenius-theorem/perron-frobenius.md)
- [LaSalle's invariance principle](../../../Dynamics/smooth-dynamics/lasalle-s-invariance-principle/lasalle.md)

## Sources

- A. Lajmanovich and J. A. Yorke, ["A deterministic model for gonorrhea in a nonhomogeneous population"](https://doi.org/10.1016/0025-5564(76)90125-5), *Mathematical Biosciences* 28 (1976), no. 3–4, 221–236, Theorem 3.1.
- P. Van Mieghem, J. Omic, and R. Kooij, ["Virus spread in networks"](https://doi.org/10.1109/TNET.2008.925623), *IEEE/ACM Transactions on Networking* 17 (2009), no. 1, 1–14, Theorem 1 and Section III.
- R. Pastor-Satorras, C. Castellano, P. Van Mieghem, and A. Vespignani, ["Epidemic processes in complex networks"](https://doi.org/10.1103/RevModPhys.87.925), *Reviews of Modern Physics* 87 (2015), no. 3, 925–979, Section III.C.
