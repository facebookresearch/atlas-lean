# Learning DNF in time 2^{Õ(n^{1/3})}

Klivans and Servedio proved that every polynomial-size DNF formula is a polynomial threshold function of degree about the cube root of n, so DNF formulas are PAC learnable in time two to the order cube root of n up to logarithmic factors.

**Theorem (Klivans–Servedio, 2004).** There is an absolute constant $c$ such that for all $n \ge 1$ and $s \ge 1$, every DNF formula over $x_1, \ldots, x_n$ with at most $s$ terms is computed by a polynomial threshold function $\mathrm{sign}(p(x))$ (with $p(x) \ne 0$ on $\{0,1\}^n$), where $p$ is a real polynomial of degree at most $c\,n^{1/3}\log(2s)$. Consequently, $s$-term DNF formulas over $\{0,1\}^n$ are PAC learnable under arbitrary distributions, with hypotheses that are polynomial threshold functions, from random examples in time $2^{O(n^{1/3}\log(n+1)\log(2s))}\cdot\mathrm{poly}(1/\varepsilon, \log(1/\delta))$; in particular in time $2^{\tilde O(n^{1/3})}$ for $s = \mathrm{poly}(n)$.

## Expansion

Two lemmas combine. First, a DNF formula with $s$ terms each of length at most $t$ has a polynomial threshold function of degree $O(\sqrt{t}\log(2s))$, using Chebyshev polynomials to approximate the OR of the terms after representing each short term as a polynomial of degree $t$. Second, any $s$-term DNF can be written as a decision tree of rank-type structure whose internal nodes query variables and whose leaves are DNFs with terms of length at most $n^{1/3}$, where the tree has depth bounded so that a polynomial threshold function for the whole formula is obtained by combining the leaf representations with degree $O(n^{1/3}\log(2s))$; this uses a greedy process that splits on the variable appearing in many long terms. The learning algorithm runs linear programming (or Perceptron-type learning of halfspaces) over the $n^{O(d)}$ monomials of degree at most $d$, with sample size controlled by the VC dimension of degree-$d$ threshold functions.

Key unstated prerequisites needed before this node is ready for formalization:

- Chebyshev polynomial approximation of OR and degree bounds for DNFs with short terms.
- Decomposition of DNF formulas into trees with short-term DNF leaves.
- Learning polynomial threshold functions by linear programming over monomial features.

## Depends on

- [Distribution-free PAC learning of DNF formulas](../distribution-free-learning-of-dnf-formulas.md)

## Proof depends on

- [Distribution-free PAC learning of DNF formulas](../distribution-free-learning-of-dnf-formulas.md)
- [Efficient PAC learning of representation classes](efficient-pac-learning-of-representation-classes.md)

## Sources

- A. R. Klivans and R. A. Servedio, "Learning DNF in time 2^{Õ(n^{1/3})}", Journal of Computer and System Sciences 68(2) (2004), 303–318, [doi:10.1016/j.jcss.2003.07.007](https://doi.org/10.1016/j.jcss.2003.07.007) (polynomial threshold degree bound for DNF and the resulting learning algorithm).
