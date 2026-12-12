# Adaptive query complexity of testing monotonicity of Boolean functions

Must every adaptive tester for monotonicity of Boolean functions on $\{0,1\}^n$ make $\tilde\Omega(\sqrt{n})$ queries, matching the nonadaptive upper bound $\tilde O(\sqrt{n}/\varepsilon^2)$ up to polylogarithmic factors? The best adaptive lower bound is $\Omega(n^{1/2 - c})$ for every constant $c > 0$, leaving a subpolynomial gap.

A function $f : \{0,1\}^n \to \{0,1\}$ is monotone if $f(x) \le f(y)$ whenever $x_i \le y_i$ for all $i$. Its distance from monotonicity is the least fraction of the $2^n$ points at which $f$ must be changed to become monotone. An $\varepsilon$-tester queries $f$, possibly adaptively, accepts every monotone $f$ with probability at least $2/3$ and rejects every $f$ at distance at least $\varepsilon$ with probability at least $2/3$. Let $q(n, \varepsilon)$ be the least worst-case number of queries of such a tester. Khot, Minzer and Safra give $q(n, \varepsilon) = \tilde O(\sqrt{n}/\varepsilon^2)$ with a nonadaptive one-sided tester, and Chen, Chen, Cui, Pires and Stockwell prove that for every constant $c > 0$ there is a constant $\varepsilon_0 > 0$ with $q(n, \varepsilon_0) = \Omega(n^{1/2 - c})$, so $q(n, \varepsilon_0) = n^{1/2 - o(1)}$. The question asks whether, for some constant $\varepsilon_0 > 0$,

$$
q(n, \varepsilon_0) \ge \frac{\sqrt{n}}{\mathrm{polylog}(n)},
$$

or whether adaptivity saves a factor larger than every polylogarithm, that is, $q(n, \varepsilon) \le \sqrt{n}/g(n)$ for some $g(n) = n^{o(1)}$ growing faster than every power of $\log n$, for every constant $\varepsilon$.

## What would settle it

An adaptive lower bound of $\sqrt{n}/\mathrm{polylog}(n)$ for some constant $\varepsilon_0$ would show that the Khot-Minzer-Safra tester is optimal up to polylogarithmic factors among all testers. An adaptive tester whose query count is below $\sqrt{n}/\mathrm{polylog}(n)$ for every polylogarithm would show that adaptivity helps by a superpolylogarithmic, though subpolynomial, factor.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. The [edge tester](../edge-tester-for-monotonicity.md) uses $O(n/\varepsilon)$ queries; directed isoperimetric inequalities brought nonadaptive testing down to $\tilde O(\sqrt{n}/\varepsilon^2)$. Belovs and Blais gave the first polynomial adaptive lower bound, $\tilde\Omega(n^{1/4})$, improved to $\tilde\Omega(n^{1/3})$ by Chen, Waingarten and Xie, and to $\Omega(n^{1/2 - c})$ for every constant $c > 0$ by Chen, Chen, Cui, Pires and Stockwell (STOC 2026), against two-sided adaptive testers. The remaining gap between $n^{1/2 - o(1)}$ and $\tilde O(\sqrt{n})$ is subpolynomial.

## Depends on

None.

## Proof depends on

None.

## Sources

- S. Khot, D. Minzer, S. Safra, "On Monotonicity Testing and Boolean Isoperimetric Type Theorems", FOCS 2015; SIAM Journal on Computing 47(6) (2018), [ECCC report TR15-011](https://eccc.weizmann.ac.il/report/2015/011/).
- X. Chen, E. Waingarten, J. Xie, "Beyond Talagrand Functions: New Lower Bounds for Testing Monotonicity and Unateness", STOC 2017, arXiv:1702.06997v2.
- M. Chen, X. Chen, H. Cui, W. Pires, J. Stockwell, "Boolean function monotonicity testing requires (almost) n^{1/2} queries", STOC 2026, [arXiv:2511.04558](https://arxiv.org/abs/2511.04558).
