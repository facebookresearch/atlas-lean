# Universal optimality of the geometric mechanism

Ghosh, Roughgarden and Sundararajan proved that for count queries the geometric mechanism is simultaneously optimal for every user who post-processes its output optimally, whatever the user's prior and monotone loss function.

**Theorem (Ghosh–Roughgarden–Sundararajan, 2012).** Fix a database size $n \ge 1$ and a privacy level $0 < \alpha < 1$. Databases are elements of $\mathcal{D}^n$ for a finite row domain $\mathcal{D}$, two databases are neighbours if they agree in $n-1$ rows, and a count query $f$ returns the number $f(d) \in N = \{0, 1, \dots, n\}$ of rows satisfying a fixed non-trivial predicate. A mechanism $M$ with countable range $R$ is $\alpha$-differentially private if for every output $r$ and neighbours $d_1, d_2$ we have $\alpha \Pr[M(d_2) = r] \le \Pr[M(d_1) = r] \le \alpha^{-1} \Pr[M(d_2) = r]$, and it is oblivious if its output distribution depends only on $f(d)$. A user is given by a prior $(p_i)_{i \in N}$ and a loss function $\ell(i, r) \ge 0$ that is nondecreasing in $\lvert i - r \rvert$ for each fixed $i$; the user's expected loss for an oblivious mechanism $x = (x_{ir})$ with range $N$ is $\sum_{i \in N} p_i \sum_{r \in N} x_{ir}\, \ell(i, r)$. Let $x^G$ be the $\alpha$-geometric mechanism, which outputs $f(d) + Z$ with $\Pr[Z = z] = \frac{1 - \alpha}{1 + \alpha} \alpha^{\lvert z \rvert}$ for $z \in \mathbb{Z}$ (a probability law precisely because $0 < \alpha < 1$; at $\alpha = 1$ all these values vanish). For every user $u$, if $y^u$ is a remap of the outputs of $x^G$ into $N$ that minimizes $u$'s expected loss among all randomized remaps, then the induced mechanism $y^u \circ x^G$ minimizes $u$'s expected loss over all oblivious $\alpha$-differentially private mechanisms with range $N$.

## Expansion

For a fixed user, optimizing over oblivious $\alpha$-private mechanisms is a linear program in the variables $x_{ir}$ with constraints $\alpha x_{(i+1) r} \le x_{ir} \le \alpha^{-1} x_{(i+1) r}$ and row sums one. The proof shows that every such linear program has an optimal vertex whose constraint pattern, analyzed column by column, is exactly the pattern of a mechanism obtained from the geometric mechanism by a deterministic remap of contiguous output intervals, and then that the optimal remap of $x^G$ for that user does at least as well. The statement concerns optimal mechanisms for each user; it does not assert that every $\alpha$-private mechanism factors through $x^G$, and for some private mechanisms no such factorization exists.

Key unstated prerequisites needed before this node is ready for formalization:

- Oblivious mechanisms for count queries and the equivalent ratio constraints between consecutive query results.
- Bayesian post-processing (remapping) of mechanism outputs and its optimal deterministic form.
- Vertex structure of the user-specific linear program and the characterization of mechanisms induced by deterministic remaps.

## Depends on

- [Two-sided geometric mechanism](../../discrete-privacy-mechanisms/geom-mech.md)

## Proof depends on

- [Two-sided geometric mechanism](../../discrete-privacy-mechanisms/geom-mech.md)

## Sources

- A. Ghosh, T. Roughgarden and M. Sundararajan, "Universally Utility-maximizing Privacy Mechanisms", SIAM J. Comput. 41(6) (2012), 1673–1693, [https://doi.org/10.1137/09076828x](https://doi.org/10.1137/09076828x) (Theorem 3.1, with the model of §2 and the linear-programming proof of §5, numbered as in the full version).
