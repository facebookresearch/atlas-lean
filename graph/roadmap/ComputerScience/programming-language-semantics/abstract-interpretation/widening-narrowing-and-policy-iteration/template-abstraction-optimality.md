# Optimality of template abstraction

Let $T$ be a real $m\times n$ template matrix with $m,n\ge 0$ integers. Let $P\subseteq\mathbb R^n$ be any H-polyhedron, possibly empty, and $a$ any element of the template domain $\Sigma_T$. Write $\alpha_T$ for abstraction by nonnegative multipliers, $\gamma_T$ for concretization and $\preceq_T$ for inclusion of concretizations.

Then

$$
\alpha_T(P)\preceq_T a \quad\Longleftrightarrow\quad P\subseteq\gamma_T(a).
$$

If $m>0$, there is also a bound on the vectors themselves: whenever $P\subseteq\gamma_T(a)$, one has $\alpha_T(P)_i\le a_i$ for every $1\le i\le m$.

## Depends on

- [Template polyhedra and their concretization](template-polyhedra.md)
- [Template abstraction by nonnegative multipliers](template-abstraction.md)
- [H-polyhedron](../../../../Combinatorics/polytopes-simplicial-complexes/polyhedral-combinatorics-and-linear-programming/polyhedra-and-cones-basic-definitions/h-polyhedron.md)

## Proof depends on

- [Exists nonneg mul Vec eq iff](../../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/duality-and-certificates/exists-nonneg-mul-vec-eq-iff.md): the real Farkas alternative for the multiplier equations with a nonnegative slack variable.

## Sources

- S. Sankaranarayanan, H. B. Sipma, and Z. Manna, [*Scalable Analysis of Linear Systems using Mathematical Programming*](https://theory.stanford.edu/~srirams/papers/vmcai05.pdf), VMCAI 2005, §2.1, Theorem 1, and §3.1, Lemma 1 and its proof (authors' PDF, pp. 3 and 8–9).
