# NP-hardness of the Multivariate Quadratic problem over finite fields

For every finite field $\mathbb{F}_q$, deciding whether a system of multivariate quadratic equations over $\mathbb{F}_q$ has a solution in $\mathbb{F}_q^n$ is NP-complete.

Let $\mathbb{F}_q$ be any finite field of order $q \ge 2$.

**Theorem (Garey–Johnson, 1979 for $\mathbb{F}_2$; stated for general finite fields $\mathbb{F}_q$ in Patarin–Goubin, 1997).** Decision $\mathrm{MQ}(\mathbb{F}_q)$ is NP-complete:

1. **Membership in NP:** A candidate solution $x \in \mathbb{F}_q^n$ has bit length $O(n \log q)$, and evaluating $m$ quadratic polynomials at $x$ takes $O(m n^2 \log^2 q)$ bit operations.
2. **NP-hardness from CNF-SAT:** Given any CNF formula $\Phi$ with variables $u_1, \dots, u_r$ and clauses $C_1, \dots, C_s$, introduce variables $x_1, \dots, x_r$ constrained by the quadratic booleanity equations $x_i(x_i - 1) = 0$ ($1 \le i \le r$). Encode each literal $\ell$ as $L(u_i) = x_i$ and $L(\neg u_i) = 1 - x_i$. For each clause $C = (\ell_1 \vee \dots \vee \ell_k)$ of width $k \ge 1$:
   - if $k = 1$, add the linear constraint $1 - L(\ell_1) = 0$;
   - if $k = 2$, add the quadratic constraint $(1 - L(\ell_1))(1 - L(\ell_2)) = 0$;
   - if $k \ge 3$, introduce $k - 2$ auxiliary variables $z_1, \dots, z_{k-2}$ and the $k - 1$ quadratic constraints

$$
z_1 - (1 - L(\ell_1))(1 - L(\ell_2)) = 0, \qquad z_j - z_{j-1}(1 - L(\ell_{j+1})) = 0 \quad (2 \le j \le k - 2), \qquad z_{k-2}(1 - L(\ell_k)) = 0.
$$

Then $\Phi$ is satisfiable if and only if the resulting polynomial-size system of quadratic equations has a solution in $\mathbb{F}_q$.

## Proof sketch

Since $\mathbb{F}_q$ is a field (an integral domain), $x_i(x_i - 1) = 0$ forces $x_i \in \{0, 1\}$ for every $i$, so each $1 - L(\ell_j) \in \{0, 1\}$ vanishes iff literal $\ell_j$ evaluates to true. For every clause $C = (\ell_1 \vee \dots \vee \ell_k)$, inductively substituting $z_j = \prod_{t=1}^{j+1} (1 - L(\ell_t))$ shows that the clause constraints are satisfiable iff $\prod_{t=1}^k (1 - L(\ell_t)) = 0$, which over the integral domain $\mathbb{F}_q$ holds iff at least one literal $\ell_t$ is true. Conversely, any satisfying Boolean assignment uniquely determines every auxiliary variable $z_j \in \{0, 1\}$. Applying the Cook–Levin theorem completes NP-hardness over every finite field $\mathbb{F}_q$.

## Depends on

- [Multivariate Quadratic (MQ) problem over a finite field](multivariate-quadratic-problem.md)
- [Cook–Levin theorem: SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Proof depends on

- [Multivariate Quadratic (MQ) problem over a finite field](multivariate-quadratic-problem.md)
- [Cook–Levin theorem: SAT is NP-complete](../../../../TheoryOfComputation/np-completeness/cook-levin/cook-levin-sat-np-complete.md)

## Sources

- M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H. Freeman, 1979, Appendix A7.2, Problem AN9 ($\mathbb{F}_2$ case).
- J. Patarin and L. Goubin, "Trapdoor One-Way Permutations and Multivariate Polynomials", *ICICS 1997*, LNCS 1334, Springer, 1997, Section 2 (general finite fields $\mathbb{F}_q$) ([DOI 10.1007/BFb0028491](https://doi.org/10.1007/BFb0028491)).
