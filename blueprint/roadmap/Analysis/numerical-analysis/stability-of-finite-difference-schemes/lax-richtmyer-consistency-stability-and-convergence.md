# Consistency, stability and convergence of a linear scheme

Let $\mathcal B$ be a Banach space and $T > 0$. A *well-posed linear initial value problem* on $[0, T]$ is given here by its solution operators: bounded linear operators $E(t)$ on $\mathcal B$, $0 \le t \le T$, with $E(0) = I$, $E(t + t') = E(t)E(t')$ whenever $t, t', t + t' \in [0, T]$, $t \mapsto E(t)u_0$ continuous for every $u_0$, and $\sup_{0 \le t \le T} \|E(t)\| < \infty$; the solution with initial data $u_0$ is $u(t) = E(t)u_0$. A *linear scheme* is a family of bounded linear operators $S_k : \mathcal B \to \mathcal B$ indexed by time steps $k \in (0, k_0]$, used as $v^{n+1} = S_k v^n$, so $v^n = S_k^n v^0$; any spatial mesh is a fixed function of $k$. The scheme is

- *consistent* if there is a dense subspace $\mathcal D \subseteq \mathcal B$ with $E(t)\mathcal D \subseteq \mathcal D$ such that for every $u_0 \in \mathcal D$

    $$\sup_{0 \le t \le T - k} \frac{\|E(t + k)u_0 - S_k E(t) u_0\|}{k} \to 0 \quad \text{as } k \to 0,$$

    and *consistent of order $p > 0$* if the supremum is $O(k^{p})$ for each $u_0 \in \mathcal D$;

- *convergent* if for every $u_0 \in \mathcal B$, every $t \in [0, T]$ and all sequences $k_j \to 0$ and integers $n_j \ge 0$ with $n_j k_j \to t$, $\|S_{k_j}^{n_j} u_0 - E(t)u_0\| \to 0$;

- *stable* if there are $\tau \in (0, k_0]$ and a constant $C$ with $\|S_k^n\| \le C$ for all $k \in (0, \tau)$ and all integers $n \ge 0$ with $0 \le nk \le T$.

Stability, like consistency and convergence, concerns only small time steps: the operators $S_k$ for $k \ge \tau$ are unrestricted. It refers only to the scheme, not to the problem it approximates, and all three notions depend on the norm of $\mathcal B$: a scheme can be stable in one norm and unstable in another. Implicit schemes are included when each step defines a bounded operator, and multistep schemes after rewriting them as one-step schemes for vectors of consecutive levels.

## Depends on

## Proof depends on

## Sources

- L. N. Trefethen, *Finite Difference and Spectral Methods for Ordinary and Partial Differential Equations*, unpublished text, 1996, available from the author's web page, Section 4.2: the abstract initial value problem (4.2.1) and its well-posedness, the scheme (4.2.2)–(4.2.3) with the mesh a function of $k$, the definitions of order of accuracy and consistency (4.2.4), convergence (4.2.7) and stability (4.2.8), and the remarks after Theorem 4.2. The source's treatment is explicitly sketchy and defers rigor to Richtmyer and Morton. This page states the notions in the form in which the equivalence theorem holds: through solution operators $E(t)$; with consistency on a dense invariant set of initial data, as the source's remark that the operator need only be defined on a dense subset indicates, and uniform in $t$; with convergence along all sequences $n_j k_j \to t$; and, as the source's remark that the theory concerns the limit in which $t$ is fixed and $k \to 0$ suggests, with stability required only for steps below some $\tau > 0$ (the source's (4.2.8) asks it for all steps, and convergence alone cannot give a bound for steps bounded away from $0$). <https://people.maths.ox.ac.uk/trefethen/pdetext.html>
