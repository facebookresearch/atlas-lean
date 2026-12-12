# Polynomial-time learning of decision trees from uniform random examples

Can Boolean decision trees of size $s$ on $n$ variables be learned to accuracy $\varepsilon$ from uniform random examples alone, without membership queries, in time $\mathrm{poly}(n, s, 1/\varepsilon)$? The best known algorithms take quasi-polynomial time, about $n^{O(\log s)}$.

A decision tree on variables $x_1, \dots, x_n$ is a rooted binary tree whose internal nodes are labelled by variables, with the two outgoing edges labelled $0$ and $1$, and whose leaves are labelled $0$ or $1$; it computes $f : \{0,1\}^n \to \{0,1\}$ by following the path selected by $x$. Its size is its number of leaves. A learner receives independent examples $(x, f(x))$ with $x$ uniform on $\{0,1\}^n$, where $f$ is computed by some decision tree of size at most $s$, and must output, with probability at least $1 - \delta$, a hypothesis $h$, of any form evaluable in polynomial time, with $\Pr_x[h(x) \ne f(x)] \le \varepsilon$. The question asks for a learner whose running time is bounded by

$$
\mathrm{poly}\big(n, s, 1/\varepsilon, \log(1/\delta)\big)
$$

for all $n$, $s$, $\varepsilon$, $\delta$ and every such $f$.

## What would settle it

A learner meeting this bound would answer the question positively; since every $k$-junta is computed by a decision tree of size at most $2^k$, it would also give polynomial-time learning of $O(\log n)$-juntas ([juntas](polytime-pac-learning-of-log-n-juntas.md)). A negative answer would require a lower bound against all algorithms; superpolynomial lower bounds in the statistical-query model, or hardness from standard assumptions for uniform examples, would be evidence.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Ehrenfeucht and Haussler learn size-$s$ trees in time $n^{O(\log s)}$ under every distribution, using that such trees have rank at most $\log_2 s$. With membership queries the problem is solvable in polynomial time under the uniform distribution ([Kushilevitz-Mansour](../../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/kushilevitz-mansour-learning.md)). O'Donnell and Servedio learn monotone decision trees from uniform examples in polynomial time; for general trees the question remains as posed.

## Depends on

- [Learning from uniform random examples](../../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/learning-from-uniform-random-examples.md)

## Proof depends on

None.

## Sources

- A. Ehrenfeucht, D. Haussler, "Learning decision trees from random examples", Information and Computation 82(3) (1989), [journal page](https://www.sciencedirect.com/science/article/pii/0890540189900011).
- R. O'Donnell, R. A. Servedio, "Learning Monotone Decision Trees in Polynomial Time", SIAM Journal on Computing 37(3) (2007), DOI 10.1137/060669309.
