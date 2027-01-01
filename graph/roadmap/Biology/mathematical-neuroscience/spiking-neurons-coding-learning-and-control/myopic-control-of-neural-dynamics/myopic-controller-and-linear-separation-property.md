# Separation for linear myopic control

A controlled neural system is steered to minimize the expected squared mismatch between its one-step increment and that of a target dynamical system, plus a control penalty. When the increments are linear, the optimal control depends on the state distribution only through its mean.

**Setting.** Let $P$ be a probability measure on $\Omega$ and $X : \Omega \to \mathbb{R}^n$ a random state, each of whose coordinates lies in $L^2(P)$. Let $A$ and $T$ be real $n \times n$ matrices, $B$ a real $n \times m$ matrix and $\gamma > 0$. For a control $u \in \mathbb{R}^m$ the controlled increment is $AX + Bu$ and the target increment is $TX$ at the same state, and the *one-step cost* is

$$J(u) = \mathbb{E}\,\lVert AX + Bu - TX \rVert^2 + \gamma \lVert u \rVert^2 ,$$

with $\lVert \cdot \rVert$ the Euclidean norm. A *myopic* control minimizes $J$.

**Theorem.** A control $u$ minimizes $J$ over all of $\mathbb{R}^m$ if and only if

$$u = -(B^\top B + \gamma I_m)^{-1} B^\top (A - T)\, \mathbb{E}[X],$$

where $I_m$ is the $m \times m$ identity matrix. The minimizer exists, is unique, and depends on the law of $X$ only through its mean $\mathbb{E}[X]$.

## Sources

- D. Hocker and I. M. Park, *Myopic control of neural dynamics*, PLoS Computational Biology 15(3) (2019), e1006854, Theorem 1 and Eqs. (5)–(9); the minimizing coefficient is derived here from Eq. (5). <https://doi.org/10.1371/journal.pcbi.1006854> (PMCID: PMC6428347)
