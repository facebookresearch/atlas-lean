# Clique-counting hardness of oracle-access outcome indistinguishability

Fix $k \in \mathbb{N}$ and suppose that for some $\alpha > 0$ no randomized algorithm counts $k$-cliques in $n$-vertex graphs in time $o(n^{\alpha k})$. Then there are $X \subseteq \{0,1\}^{d^2}$ (inputs of $d^2$ bits, where $d$ plays the role of the number of graph vertices, so all time and query bounds below are in this $d$, not in the input length), an efficiently sampleable distribution $D^*$ and a class of distinguishers running in time $\tilde O(d^3)$ with $\tilde O(d)$ oracle queries such that, for $\varepsilon = 1/(100k)$, no predictor running in time $d^{\alpha k}\log^{-\omega(1)}(d)$ is $\varepsilon$-oracle-access outcome indistinguishable.

Oracle-access OI predictors of size $s\cdot q^{O(1/\varepsilon^2)}$ exist for distinguishers of size $s$ making $q$ queries ([Existence of oracle-access outcome indistinguishable predictors](oracle-access-oi-circuit-upper-bound.md)); this lower bound shows that the exponential dependence on $1/\varepsilon$ there is necessary up to polynomial factors.

## Remarks

The source's claims beyond the statement above. Intuitively, code-access OI can implement oracle access through simulation, with a mild encoding overhead (Section 1.2 and its footnote; Section 5.3). These hardness results stand in contrast to sample-access OI, for which efficient predictors always exist (Section 1.2).

## Depends on

- [Outcome indistinguishability and its access hierarchy](outcome-indistinguishability.md)

## Proof depends on

None.

## Sources

- C. Dwork, M. P. Kim, O. Reingold, G. N. Rothblum, G. Yona, "Outcome Indistinguishability", STOC (2021), arXiv:2011.13426, Theorem 5 (Section 1.2, with domain $\{0,1\}^{d^2}$); formal statement Corollary 6.9 (Section 6.2).
