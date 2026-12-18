# Polynomial-time learning of logarithmic-size juntas under the uniform distribution

Can $k$-juntas on $n$ Boolean variables be learned from uniform random examples in time $\mathrm{poly}(n, 2^k)$, so that $O(\log n)$-juntas are learnable in polynomial time? Even an $n^{o(k)}$-time algorithm is open; the best known running time is about $n^{0.6k}$.

A function $f : \{0,1\}^n \to \{0,1\}$ is a $k$-junta if there are a set $J \subseteq \{1, \dots, n\}$ with $|J| \le k$ and a function $g : \{0,1\}^{J} \to \{0,1\}$ such that $f(x) = g(x_J)$ for all $x$. A learner receives independent examples $(x, f(x))$ with $x$ uniform on $\{0,1\}^n$ and must output, with probability at least $1 - \delta$, a hypothesis $h$ with $\Pr_x[h(x) \ne f(x)] \le \varepsilon$. The first question asks for a learner running in time

$$
\mathrm{poly}\big(n, 2^{k}, 1/\varepsilon, \log(1/\delta)\big)
$$

for all $n$, $k \le n$ and every $k$-junta $f$. The weaker question asks whether, for every constant $\beta > 0$, some learner runs in time $n^{\beta k} \cdot \mathrm{poly}(2^k, 1/\varepsilon, \log(1/\delta))$ for all sufficiently large $k$.

## What would settle it

An algorithm with either running time would answer the corresponding question positively. A negative answer would need a lower bound against all algorithms, which is out of reach unconditionally; lower bounds in restricted models such as statistical queries, or under cryptographic assumptions, would be evidence.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Exhaustive search over candidate sets $J$ takes time about $n^k$. Mossel, O'Donnell and Servedio combine Fourier analysis with learning parities over $\mathbb{F}_2$ to obtain time about $n^{\omega k/(\omega+1)}$, where $\omega < 2.376$ was the matrix multiplication exponent, roughly $n^{0.704k}$; Valiant's subquadratic correlation algorithm improves this to about $n^{0.60k}$. Parities of at most $k$ unknown variables are $k$-juntas that linear algebra over $\mathbb{F}_2$ learns from noise-free examples, but they show that statistical-query algorithms for $k$-juntas need $n^{\Omega(k)}$ queries. Polynomial-time learning of decision trees from uniform examples would imply a positive answer, because a $k$-junta is a decision tree of size at most $2^k$.

## Depends on

- [Learning from uniform random examples](../../../../TheoryOfComputation/circuit-complexity/learning-under-the-uniform-distribution/learning-from-uniform-random-examples.md)

## Proof depends on

None.

## Sources

- E. Mossel, R. O'Donnell, R. A. Servedio, "Learning functions of k relevant variables", Journal of Computer and System Sciences 69(3) (2004), DOI 10.1016/j.jcss.2004.04.002.
- G. Valiant, "Finding Correlations in Subquadratic Time, with Applications to Learning Parities and Juntas", FOCS 2012, DOI 10.1109/FOCS.2012.27; Journal of the ACM 62(2) (2015).
- A. Blum, "Open problem: Learning a function of r relevant variables", COLT 2003.
