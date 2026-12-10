# Optimal rules of persuasion with one verifiable aspect

A speaker's type is a pair $x = (x_1, x_2) \in X = X_1 \times X_2$ of *aspects*, with $X$ finite and every type having positive probability $p_x$. A listener should accept ($a$) types in a nonempty set $A \subseteq X$ and reject ($r$) types in $R = X \setminus A$; the speaker always wants acceptance. The listener can check the realization of at most one aspect. A *mechanism* $(M, f)$ maps each message $m \in M$ to a lottery $f(m) = \langle \pi_0, d_0; \pi_1, d_1; \pi_2, d_2 \rangle$: with probability $\pi_0$ no aspect is checked and the constant action $d_0 \in \{a, r\}$ is taken, and with probability $\pi_k$ aspect $k$ is checked and action $d_k(x_k)$ is taken. Each type sends a message maximizing its acceptance probability $f(m)(x) = \sum_{k : d_k(x_k) = a} \pi_k$. The induced *mistake* of type $x$ is $\mu_x = \max_m f(m)(x)$ if $x \in R$ and $1 - \max_m f(m)(x)$ if $x \in A$, and an *optimal mechanism* minimizes $\sum_x p_x \mu_x$.

**Theorem.**

1. (*L-principle*) For every mechanism and all types $(i, j) \in A$, $(i, s) \in R$ and $(t, j) \in R$: $\mu_{ij} + \mu_{is} + \mu_{tj} \ge 1$.
2. Let $(\kappa_x)_{x \in X}$ solve the linear program $\min \sum_x p_x \kappa_x$ subject to $\kappa_{ij} + \kappa_{is} + \kappa_{tj} \ge 1$ for all $(i, j) \in A$, $(i, s) \in R$, $(t, j) \in R$, and $\kappa_x \ge 0$ for all $x$. Then there is an optimal mechanism whose vector of mistakes is $(\kappa_x)$.

By part 1 the mistake vector of any mechanism is feasible for the linear program, and by part 2 the program's optimum is attained by a mechanism, so finding an optimal persuasion rule is a linear program whose constraints come from the L-principle: whenever the listener accepts a justified type, one of two unjustified types that each share one aspect with it can mimic it.

## Depends on

None: the statement introduces every object it uses.

## Proof depends on

None: the source proof uses only the model and its own computations.

## Sources

- J. Glazer and A. Rubinstein, "On optimal rules of persuasion", *Econometrica* 72(6) (2004), 1715–1736, <https://doi.org/10.1111/j.1468-0262.2004.00551.x>: Section 2 (model and mechanisms), Proposition 0 with its proof, Section 5 (the program $P(X, A, p)$), Proposition 1 with its proof. Read in the published version.
