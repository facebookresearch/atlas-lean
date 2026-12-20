# Existence of forcing-period solutions of the seasonally forced SIR model

Let $S, I, R$ be the susceptible, infective and recovered fractions of a population with birth and death rate $\mu > 0$ and recovery rate $\gamma > 0$, and let the contact rate $\beta(t)$ be a positive continuous $T$-periodic function:

$$
S' = \mu(1-S) - \beta(t)SI, \qquad I' = \beta(t)SI - (\gamma+\mu)I, \qquad R' = \gamma I - \mu R .
$$

Define the basic reproductive number with the time-averaged contact rate,

$$
\mathcal R_0 = \frac{\bar\beta}{\gamma+\mu}, \qquad \bar\beta = \frac1T\int_0^T \beta(t)\,dt .
$$

**Theorem.** If $\mathcal R_0 > 1$, the system has at least one $T$-periodic solution $(S(t),I(t),R(t))$ all of whose components are positive.

For $\mathcal R_0<1$, the infective fraction $I(t)$ tends to zero for solutions with $I(0)>0$ and nonnegative initial fractions summing to one (Ma and Ma, Section 3.1, Theorem 2, pp. 164–165, specialised to constant $\mu$).

## Remarks

The source's claims beyond the statement above. Katriel reports convergence to $(1,0,0)$ when $\mathcal R_0\le 1$ and refers to Ma and Ma (Section 1, observation (i), p. 2). The cited Theorem 2 proves decay of the infective fraction only for the strict inequality, not the critical case. Katriel also reports subharmonic and chaotic behaviour in numerical simulations and describes using a Galerkin method to compute forcing-period solutions (Section 1, observation (ii), and Section 3).

## Expansion

Since $S + I + R = 1$ is invariant, it suffices to find a $T$-periodic solution of the planar $(S,I)$ system. The proof uses Leray–Schauder degree. One embeds the problem in a homotopy to an autonomous system (constant contact rate $\bar\beta$), whose endemic equilibrium has nonzero index, and constructs a bounded open set $U$ of positive periodic functions, bounded away from the disease-free state, such that no $T$-periodic solution of any system in the homotopy lies on $\partial U$. A priori bounds come from integrating the equations over a period: for a periodic solution, $\frac1T\int_0^T \beta(t)S(t)\,dt = \gamma + \mu$, and $\mathcal R_0 > 1$ prevents the infective component from tending to zero along the homotopy. Invariance of degree then gives a solution of the forced system in $U$.

## Sources

- Guy Katriel, "Existence of periodic solutions for the periodically forced SIR model", arXiv (2013); Journal of Mathematical Sciences (2014). Section 1 (model and Theorem 1), Section 2 (proof), Section 3 (Galerkin computation). <https://doi.org/10.48550/arXiv.1307.5050>. Published version: Journal of Mathematical Sciences 201(3) (2014), 335–342, <https://doi.org/10.1007/s10958-014-1993-x>; locators above refer to the arXiv version.
- J. Ma and Z. Ma, "Epidemic threshold conditions for seasonally forced SEIR models", *Mathematical Biosciences and Engineering* 3(1) (2006), 161–172, Section 3.1, Theorem 2, <https://doi.org/10.3934/mbe.2006.3.161>.
