# Vertex policies for template closure

Let $T\in\mathbb R^{m\times n}$ be a template matrix with $m,n\ge 0$ integers. Let $c\in\Sigma_T$ have nonempty concretization $\gamma_T(c)$. Its closure is the canonical representative $c^*=\operatorname{can}_T(c)$. For $m=0$ there are no rows to evaluate. For $m>0$, this is the coordinatewise least vector with the same concretization as $c$. Put $J=\{j:1\le j\le m,\ c_j\in\mathbb R\}$, allowing $J$ to be empty.

For each row $T_i$ of $T$, let

$$
D_i=\left\{\lambda\in\mathbb R^J : \lambda\ge 0,\ \sum_{j\in J}\lambda_j T_j=T_i\right\}.
$$

Let $V_i$ be the vertices of $D_i$, that is, the points in $D_i$ that do not lie strictly between two distinct points of $D_i$. A local closure policy for a feasible row chooses one such vertex and returns its objective value $\sum_{j\in J}\lambda_j c_j$.

Each $V_i$ is finite. If $D_i$ is empty, $c_i^*=+\infty$. Otherwise $V_i$ is nonempty and

$$
c_i^*=\min_{\lambda\in D_i}\sum_{j\in J}\lambda_j c_j
     =\min_{\lambda\in V_i}\sum_{j\in J}\lambda_j c_j.
$$

## Depends on

- [Template polyhedra and their concretization](template-polyhedra.md)
- [Template abstraction by nonnegative multipliers](template-abstraction.md)
- [Finite set](../../../../SetTheory/finite-sets/finite-set.md)
- [Sum over a finite set](../../../../Algebra/big-operators/sums-and-products-over-finite-sets/sum.md)

## Proof depends on

- [Optimality of template abstraction](template-abstraction-optimality.md)
- [A linear program attaining its minimum attains it at a basic point](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/exists-basic-optimal.md)
- [Finitely many basic feasible points](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/finite-basic.md)
- [Basic feasible points are the extreme points](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/basic-feasible-solutions/is-basic-pt-iff-mem-extreme-points.md)

## Sources

- S. Gaubert, E. Goubault, A. Taly, and S. Zennou, [*Static Analysis by Policy Iteration on Relational Domains*](https://www.lix.polytechnique.fr/Labo/Sarah.Zennou/Papers/Esop07.pdf), ESOP 2007, §2.2 (closure on template constraint matrices) and §3.2 (closure policies for these matrices), authors' PDF, pp. 6 and 12.
- S. Sankaranarayanan, H. B. Sipma, and Z. Manna, [*Scalable Analysis of Linear Systems using Mathematical Programming*](https://theory.stanford.edu/~srirams/papers/vmcai05.pdf), VMCAI 2005, §3.1, Definition 8 and the following claim (authors' PDF, p. 9).
