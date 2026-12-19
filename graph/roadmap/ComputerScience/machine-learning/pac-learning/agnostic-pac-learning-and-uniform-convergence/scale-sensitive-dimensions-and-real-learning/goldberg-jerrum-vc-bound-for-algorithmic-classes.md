# Goldberg-Jerrum VC bound for concept classes defined by arithmetic algorithms

Classes whose membership is a Boolean combination of $s$ polynomial sign conditions of degree at most $D$ in $k$ real parameters have VC dimension at most $2k\log_2(8eDs)$, and classes decided by $t$-step real-arithmetic programs have VC dimension $O(kt)$.

Let $C = \{c_\theta : \theta \in \mathbb{R}^k\}$ be a class of subsets of a domain $X$.

**Theorem (Goldberg-Jerrum).** (i) Suppose that for every $x \in X$ the membership $x \in c_\theta$ is given by a Boolean formula in at most $s \ge 1$ atomic predicates, each a polynomial inequality or equality in $\theta$ of degree at most $D \ge 1$ (the formula and the polynomials may depend on $x$). Then

$$
\operatorname{VCdim}(C) \le 2k \log_2(8eDs) .
$$

(ii) Suppose instead that there is an algorithm that, on input $(\theta, x)$ with $x \in \mathbb{R}^n$, decides whether $x \in c_\theta$ using at most $t$ steps, each an arithmetic operation $+, -, \times, \div$ on real numbers (division only by nonzero values), a jump conditioned on a comparison of real numbers, or an accept/reject output. Then $\operatorname{VCdim}(C) = O(kt)$. In both cases $C$ is PAC learnable with sample size polynomial in $k$, $\log(Ds)$ (respectively $t$), $1/\varepsilon$ and $\log(1/\delta)$.

## Expansion

For (i), shattering $m$ points requires $2^m$ distinct sign patterns of the $ms$ polynomials obtained from the points, while Warren's theorem bounds the number of sign patterns of $N$ polynomials of degree at most $D$ in $k$ variables by $(8eDN/k)^k$; comparing gives $m \le 2k\log_2(8eDs)$. For (ii), each computation path is described by at most $2^t$ polynomial conditions of degree at most $2^t$, reducing (ii) to (i) with $\log(Ds) = O(t)$. A good expansion adds pages for Warren's sign-pattern bound and the path-to-polynomial translation.

## Depends on

- [Fundamental theorem of statistical learning (binary, 0-1 loss)](../../../generalization-bounds-and-concentration/vc-and-natarajan-classes/fundamental-theorem-of-statistical-learning.md)

## Proof depends on

- [Sauer bound for the growth function](../../sample-complexity-and-combinatorial-dimensions/growth-function-and-sauer-closed-form/growth-function-le-sum.md)

## Sources

- Paul W. Goldberg, Mark R. Jerrum, *Bounding the Vapnik-Chervonenkis dimension of concept classes parameterized by real numbers*, Machine Learning 18(2-3) (1995), Theorems 2.2 and 2.3 (polynomial sign conditions and arithmetic algorithms). <https://doi.org/10.1023/a:1022847329178>
- Hugh E. Warren, *Lower bounds for approximation by nonlinear manifolds*, Transactions of the American Mathematical Society 133(1) (1968), Theorem 3 (sign-pattern count). <https://doi.org/10.1090/S0002-9947-1968-0226281-1>
