# The shortest superstring problem is MAX SNP-hard

The shortest common superstring problem asks for a [common superstring](shortest-superstring-greedy/is-superstring.md) of minimum length
[$\mathrm{OPT}(S)$](shortest-superstring-greedy/opt-length.md) of a given finite set $S$ of strings. The alphabet is finite and may grow
with the input. The problem is MAX SNP-hard: every problem in the class
[MAX SNP](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/maxsnpproblem.md)
L-reduces to it. The problems in that class are maximization problems, while this one is a minimization problem, so the gap of a solution
is the optimum minus its value on one side and its length minus the minimum on the other. That is, for every MAX SNP problem $M$, with
value $v_M(x, y)$ of a solution $y$ for an instance $x$ and
[optimum](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/opt-val.md) $\mathrm{opt}_M(x)$,
there are polynomial-time computable maps $f$ and $g$ and constants $\alpha, \beta > 0$ such that for every instance $x$ of $M$

1. $f(x)$ is a finite set $S$ of strings with $\mathrm{OPT}(S) \le \alpha\,\mathrm{opt}_M(x)$;
2. for every common superstring $s$ of $S$, $g(x, s)$ is a feasible solution for $x$ in $M$, and
   $\mathrm{opt}_M(x) - v_M(x, g(x, s)) \le \beta\,(|s| - \mathrm{OPT}(S))$.

## Depends on

- [Is Superstring](shortest-superstring-greedy/is-superstring.md)
- [Opt Length](shortest-superstring-greedy/opt-length.md)
- [MAXSNP problems](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/maxsnpproblem.md)
- [Optimum of an NPO problem](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/opt-val.md)

## Proof depends on

None.

## Proof outline

The L-reduction is from the problem of finding a shortest Hamiltonian path in a complete directed graph whose arcs
have cost $1$ or $2$ and in which every vertex has a bounded number of arcs of cost $1$. This is a minimization problem as well,
and the gap of a path is its cost minus the minimum cost.

## Remarks

The source's claims beyond the statement above. Blum, Jiang, Li, Tromp and Yannakakis define L-reductions for maximization and
minimization problems alike, with the distance of the cost of a solution from the optimum on both sides (Sec. 7). For two maximization
problems this is the [L-reduction](../../../TheoryOfComputation/pcp-and-inapproximability/approximability-of-max-3sat/lreduces.md)
in which both gaps are the optimum minus the value. With that formula and lengths as values, a superstring longer than the shortest one
would get a negative gap: for $S = \{a\}$, the superstring $aa$ would have the gap $1 - 2 = -1$. The authors add that the strings
built by the L-reduction have length at most $4$, so that the maximization version is MAX SNP-hard as well (Sec. 7,
p. 20): to maximize the total compression, that is, the sum of the lengths of the strings in $S$ minus the length of the superstring. For a
substring-free $S$, its maximum is the largest sum of the overlaps of consecutive strings in an ordering of $S$; a cycle cover can have a
larger total overlap. They credit the MAX SNP-hardness of the traveling salesman problem with distances $1$ and $2$, already
in the restricted form above, to Papadimitriou and Yannakakis (Sec. 7, p. 19).

## Sources

- A. Blum, T. Jiang, M. Li, J. Tromp and M. Yannakakis, "Linear approximation of shortest superstrings", *J. ACM* 41 (1994), 630–647, <https://doi.org/10.1145/179812.179818>, read in the authors' preprint <https://www.cs.cmu.edu/~avrim/Papers/superstring.pdf> (page numbers of the preprint): Sec. 7, the definition of L-reductions and MAX SNP-hardness, and Theorem 18 with its proof, pp. 18–20.
