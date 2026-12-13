# Clarkson's Las Vegas algorithm for low-dimensional linear programming

Random sampling that keeps only the constraints violated by the optimum of a sample solves a linear program with n constraints in d variables with an expected number of arithmetic operations that is linear in n plus lower-order terms in the square root and the logarithm of n.

**Theorem (Clarkson, 1995).** Consider linear programs $\max\{c^{\top}x : Ax \le b\}$ with $A \in \mathbb{R}^{n \times d}$, $b \in \mathbb{R}^n$, $c \in \mathbb{R}^d$, $n, d \ge 1$, in the unit-cost arithmetic model (exact arithmetic operations and comparisons on real numbers, each at unit cost; the bound counts operations, not bit cost). There is a Las Vegas algorithm (a randomized algorithm whose output is always correct) that reports that the program is infeasible, or returns a ray contained in the feasible set along which $c^{\top}x$ increases without bound, or returns an optimal point (the optimal point of minimum Euclidean norm), and whose expected number of arithmetic operations is, for every input,

$$
O(d^2 n) + (\log n)\, O(d)^{d/2 + O(1)} + O(d^4 \sqrt{n}\, \log n) \qquad (n \to \infty).
$$

Here the asymptotics is in $n$ with $d$ arbitrary, and the constants hidden in the three $O(\cdot)$ terms (including the one in the exponent) do not depend on $d$. The expectation is over the algorithm's random choices only.

## Expansion

*Normalization* (Section 2.1). A phase-1 program $\max\{t : Ax + t\mathbf{1} \le b,\ t \le 0\}$ yields a feasible point or certifies infeasibility; translating the feasible point to the origin gives $b \ge 0$. A bounded program is assigned its unique minimum-norm optimal point, and an unbounded one the unique ray from the origin in the direction of the minimum-norm optimum of the bounded program $\{Ay \le 0,\ c^{\top}y = 1\}$. Thus every subset $R$ of the constraints has a unique optimum $x^*(R)$, determined by a basis of at most $d$ constraints, and violation of a constraint by $x^*(R)$ is well defined.

*Recursive algorithm.* If $n \le 9d^2$, solve directly by a simplex-type method; it visits each vertex of the feasible region at most once, there are $O(d)^{d/2 + O(1)}$ vertices by the upper bound theorem, and each costs $d^{O(1)}$. Otherwise start with $V^* = \emptyset$ and repeat: draw a uniformly random $R \subseteq S \setminus V^*$ of size $r = d\sqrt{n}$ (possible since $n > 9d^2$ gives $r < n$), compute $x^* = x^*(R \cup V^*)$ recursively, and let $V$ be the set of constraints violated by $x^*$; the round is *successful* if $|V| \le 2\sqrt{n}$, and then $V^* \leftarrow V^* \cup V$; stop and return $x^*$ when $V = \emptyset$. By Lemma 3.1, a nonempty $V$ contains a constraint of every basis $S^*$ of $S$ (comparison in the lexicographic order of $(x_1, -\|x\|^2)$ after rotating $c$ to $e_1$); such a constraint is not yet in $V^*$, whose members $x^*$ satisfies, so at most $d + 1$ successful rounds occur. By Lemma 3.2 (a Clarkson–Shor sampling bound), $\mathbb{E}|V| \le d(n - r + 1)/(r - d)$, and Markov's inequality gives success probability at least $1/2$ (Lemma 3.3). Hence the expected number of rounds is at most $2(d+1)$, each recursive call has $O(d\sqrt{n})$ constraints, and checking violations costs $O(dn)$ per round. The *mixed* algorithm makes the recursive calls with an iterative variant that doubles the weights of violated constraints after successful rounds and needs $O(d \log n)$ expected rounds (Theorem 3.4); solving the resulting recurrence gives the bound (Theorem 3.5).

Key unstated prerequisites needed before this node is ready for formalization:

- Unique optima via the phase-1 reduction and minimum-norm tie-breaking, including the ray convention for unbounded programs
- Bases: the optimum of any constraint subset is determined by at most $d$ of its constraints, and a nonempty violator set meets every basis (Lemma 3.1)
- The sampling bound $\mathbb{E}|V| \le d(n - r + 1)/(r - d)$ for the constraints violated by the optimum of a random $r$-subset (Lemma 3.2)
- Simplex-type solution of programs with $O(d^2)$ constraints, with the vertex count bounded by the upper bound theorem
- Multiplicative-weights analysis of the iterative reweighting variant (Theorem 3.4)

## Depends on

None.

## Proof depends on

- [Upper bound theorem (McMullen)](../../../Combinatorics/polytopes-simplicial-complexes/face-numbers-of-convex-polytopes/upper-bound-theorem.md)

## Sources

- K. L. Clarkson, "Las Vegas algorithms for linear and integer programming when the dimension is small", *Journal of the ACM* 42(2) (1995), 488–499, [https://doi.org/10.1145/201019.201036](https://doi.org/10.1145/201019.201036) (Theorem 3.5, with Section 2.1 and Lemmas 3.1–3.3 and Theorem 3.4).
