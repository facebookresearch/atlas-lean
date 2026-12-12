# Query complexity of testing submodularity on the Boolean cube

What is the query complexity of testing whether a function $f : \{0,1\}^n \to \mathbb{R}$ is submodular or $\varepsilon$-far from submodular in Hamming distance? The best known tester uses $(1/\varepsilon)^{O(\sqrt{n} \log n)}$ queries, and closing the gap to the lower bounds is open.

Identify $\{0,1\}^n$ with the subsets of $\{1, \dots, n\}$. A function $f$ is [submodular](../../../approximation-algorithms/maximum-n-times-coverage/is-submodular.md) if $f(S) + f(T) \ge f(S \cup T) + f(S \cap T)$ for all $S, T \subseteq \{1, \dots, n\}$. The distance of $f$ from submodularity is the least fraction of the $2^n$ points at which $f$ must be changed to become submodular. An $\varepsilon$-tester is a randomized algorithm with query access to $f$ that accepts every submodular $f$ with probability at least $2/3$ and rejects every $f$ at distance at least $\varepsilon$ with probability at least $2/3$; adaptive testers with two-sided error are allowed. Let $q(n, \varepsilon)$ be the least worst-case number of queries of an $\varepsilon$-tester. The question is to determine the growth of $q(n, \varepsilon)$; Seshadhri and Vondrák asked in particular whether

$$
q(n, \varepsilon) \le \mathrm{poly}(n/\varepsilon),
$$

or whether $q(n, \varepsilon) \le \mathrm{poly}(n)$ for each constant $\varepsilon$.

## What would settle it

A tester with $\mathrm{poly}(n/\varepsilon)$ queries would answer the question of Seshadhri and Vondrák positively. A lower bound superpolynomial in $n$ for some constant $\varepsilon$ would answer it negatively; determining $\log q(n, \varepsilon)$ up to a constant factor for constant $\varepsilon$ would settle the growth rate.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Seshadhri and Vondrák give a nonadaptive one-sided tester that checks random squares $\{S, S \cup \{i\}, S \cup \{j\}, S \cup \{i, j\}\}$ and uses $(1/\varepsilon)^{O(\sqrt{n} \log n)}$ queries. Lower bounds of $\Omega(n)$ and then $\Omega(n^2/\log n)$ for general testers are reported in the literature, the latter attributed to Hatami and Vondrák. A November 2026 preprint by Palit and Yoshida claims that every tester needs at least $2^{\sqrt{n}/5}$ queries for $\varepsilon < 10^{-8}$, which would answer the question negatively and leave a gap of a logarithmic factor in the exponent; it is an unrefereed preprint, and it poses that logarithmic factor as open.

## Depends on

- [Submodular set function](../../../approximation-algorithms/maximum-n-times-coverage/is-submodular.md)

## Proof depends on

None.

## Sources

- C. Seshadhri, J. Vondrák, "Is submodularity testable?", Innovations in Computer Science (ICS) 2011, [paper](https://theory.stanford.edu/~jvondrak/data/submod-testing.pdf).
- D. Palit, Y. Yoshida, "Submodularity Is Barely Testable", arXiv:2611.02374v1 (unrefereed preprint).
