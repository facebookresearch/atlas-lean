# Barrier certificates for invalidating biological models

**Setting.** A candidate model is $\dot x = f(x, p)$ with state $x \in X \subseteq \mathbb R^n$ and unknown parameters $p \in P \subseteq \mathbb R^m$. Experimental data are summarized as sets: at time $t_1$ the state lies in $X_1$ and at time $t_\ell > t_1$ in $X_\ell$ (measurement uncertainty and unknown initial conditions are absorbed into these sets). The model and parameter set are *invalidated* by the data if no $p \in P$ admits a trajectory with $x(t_1) \in X_1$, $x(t_\ell) \in X_\ell$ and $x(t) \in X$ for $t \in [t_1, t_\ell]$.

**Theorem (barrier certificate).** Suppose there is a function $B(x, p, t)$, differentiable with respect to $x$ and $t$, such that

$$B(x_\ell, p, t_\ell) - B(x_1, p, t_1) > 0 \qquad \text{for all } x_1 \in X_1,\ x_\ell \in X_\ell,\ p \in P,$$

$$\frac{\partial B}{\partial x}(x, p, t)\, f(x, p) + \frac{\partial B}{\partial t}(x, p, t) \le 0 \qquad \text{for all } (x, p, t) \in X \times P \times [t_1, t_\ell].$$

Then the model is invalidated by the data.

## Remarks

**The source's claims beyond the statement above.** Anderson and Papachristodoulou write: "It is emphasized that trying to invalidate complex nonlinear models through exhaustive simulation is not only computationally intractable but also inconclusive." (Abstract, Results), and "The methodology does not require any simulation of the candidate models; the algorithms presented in this paper have a worst case polynomial time complexity and can provide an exact answer to the invalidation problem." (Abstract, Conclusion). Of sum-of-squares decompositions: "The existence of a SOS decomposition is a powerful relaxation for non-negativity – in fact, it can be verified in polynomial time." (Methods).

They search for barrier certificates by sum-of-squares programming: "This essentially means that the SOS decomposition of $p(y)$ can be computed using Semidefinite Programming." The set constraints are adjoined with multipliers: "All of the multipliers have to be nonnegative (SOS), as they are used to adjoin inequality constraints to the optimization problem." Then "If a solution to the optimization problem described by (12)–(13) can be found that satisfies all the constrains (8)–(11) then a barrier certificate … has been constructed which proves that the model is invalid as per Theorem 1." (Methods). For the enzymatic reaction: "For comparison we now seek to find a barrier certificate of the form $B(x, p, \mu)$ where $\mu = e^{-\lambda t}$. Setting $\lambda = 0.8$ the algorithm is able to find a lower order certificate, in this case the barrier certificate is bounded by monomials of the state vector of degree three. We have shown for this example that the time re-parametrization can provide a more efficient means for constructing barrier certificates." (Results, "Continuous-time: Biochemical Reaction Network"). For discrete-time models: "Since $f$ was assumed to be polynomial, $F_\ell$ is also polynomial and the problem of model invalidation can be formulated as the emptiness of the following set", and "In this case the multipliers form a certificate that the set is empty, ie, that the model is invalidated by the data. These certificates can be constructed via convex optimization and sum of squares programming, as explained in the previous section. The above formulation is a special case of Positivstellensatz, a central theorem in real algebraic geometry" (Methods, "Discrete-time case").

## Sources

- J. Anderson, A. Papachristodoulou, "On validation and invalidation of biological models", BMC Bioinformatics (2009), Abstract; Methods, Theorem 1 (barrier certificate), SOS formulation (Eqs. 8–13), discrete-time case and Positivstellensatz formulation; Results, enzymatic reaction (Eq. 15) with time reparametrization. <https://doi.org/10.1186/1471-2105-10-132> (PMC2704209).
