# Barrier certificates for invalidating biological models

**Setting.** A candidate model is $\dot x = f(x, p)$ with state $x \in X \subseteq \mathbb R^n$ and unknown parameters $p \in P \subseteq \mathbb R^m$. Experimental data are summarized as sets: at time $t_1$ the state lies in $X_1$ and at time $t_\ell > t_1$ in $X_\ell$ (measurement uncertainty and unknown initial conditions are absorbed into these sets). The model and parameter set are *invalidated* by the data if no $p \in P$ admits a trajectory with $x(t_1) \in X_1$, $x(t_\ell) \in X_\ell$ and $x(t) \in X$ for $t \in [t_1, t_\ell]$.

**Theorem (barrier certificate).** Suppose there is a function $B(x, p, t)$, differentiable with respect to $x$ and $t$, such that

$$B(x_\ell, p, t_\ell) - B(x_1, p, t_1) > 0 \qquad \text{for all } x_1 \in X_1,\ x_\ell \in X_\ell,\ p \in P,$$

$$\frac{\partial B}{\partial x}(x, p, t)\, f(x, p) + \frac{\partial B}{\partial t}(x, p, t) \le 0 \qquad \text{for all } (x, p, t) \in X \times P \times [t_1, t_\ell].$$

Then the model is invalidated by the data.

## Remarks

**The source's claims beyond the statement above.** Anderson and Papachristodoulou stress that invalidating complex nonlinear models by exhaustive simulation is computationally intractable and inconclusive as well (Abstract, Results), and that their method never simulates the candidate models, its algorithms having worst-case polynomial time complexity and being able to settle the invalidation problem exactly (Abstract, Conclusion). Of sum-of-squares decompositions (Methods): having an SOS decomposition is a strong relaxation of non-negativity, and indeed it can be checked in polynomial time.

They search for barrier certificates by sum-of-squares programming (Methods): in essence, the SOS decomposition of $p(y)$ can then be computed by Semidefinite Programming; the set constraints are adjoined through multipliers, which must all be nonnegative (SOS), since they are how inequality constraints get adjoined to the optimization problem; and a solution of the optimization problem (12)–(13) meeting all the constraints (8)–(11) yields a barrier certificate, which proves the model invalid by Theorem 1. For the enzymatic reaction (Results, "Continuous-time: Biochemical Reaction Network"): for comparison they look for a barrier certificate of the form $B(x, p, \mu)$ with $\mu = e^{-\lambda t}$; with $\lambda = 0.8$ the algorithm finds a certificate of lower order, bounded here by monomials of degree three in the state vector, which shows, in this example, that re-parametrizing time can make the construction of barrier certificates more efficient. For discrete-time models (Methods, "Discrete-time case"): $f$ being polynomial by assumption, so is $F_\ell$, and model invalidation reduces to whether a set the source then writes down is empty; the multipliers then certify that this set is empty, that is, that the data invalidate the model; such certificates can be built by convex optimization and sum of squares programming, as in the preceding section; and this formulation is an instance of the Positivstellensatz, a cornerstone of real algebraic geometry.

## Sources

- J. Anderson, A. Papachristodoulou, "On validation and invalidation of biological models", BMC Bioinformatics (2009), Abstract; Methods, Theorem 1 (barrier certificate), SOS formulation (Eqs. 8–13), discrete-time case and Positivstellensatz formulation; Results, enzymatic reaction (Eq. 15) with time reparametrization. <https://doi.org/10.1186/1471-2105-10-132> (PMC2704209).
