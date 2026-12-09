# Positive semidefiniteness and trace of the normalized matching covariance

Let $p$ be any probability law on the labelled perfect matchings of a finite loopless multigraph on $2m$ vertices, with $m$ a nonnegative integer. For each edge label $e$, write $x_e=\Pr_p(e\in M)$. Put $S=\{e:x_e>0\}$ and $s=|S|$. For $M$ sampled from $p$, define a vector indexed only by $S$ and its covariance matrix by

$$
b_M(e)=\frac{\mathbf 1_{e\in M}-x_e}{\sqrt{x_e}},\qquad C=\sum_M p_M b_M b_M^{\mathsf T}.
$$

Then $C$ is positive semidefinite and $\operatorname{tr} C=s-m$. Neither entropy maximization nor maximization of a barrier deficit is required.

## Depends on

- [Is Labelled Perfect Matching](../is-labelled-perfect-matching.md)
- [Labelled Edge Indicator](../labelled-edge-indicator.md)

## Proof depends on

- [Is Labelled Perfect Matching iff card incident](../is-labelled-perfect-matching-iff-card-in.md)

## Proof sketch

The columns $\sqrt{p_M}\,b_M$ give a matrix $B$ with $C=BB^{\mathsf T}$. On the diagonal, the variance of the edge indicator is $x_e(1-x_e)$, so normalization gives $C_{ee}=1-x_e$. Each matching covers the $2m$ vertices in pairs and hence uses $m$ edges. Averaging gives $\sum_{e\in S}x_e=m$, and summing the diagonal gives the trace formula.

## Sources

- [Gram factorization, positive semidefiniteness and matrix entries](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Covariance.lean#L20-L42); [normalized indicator variance and trace](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Covariance.lean#L120-L152).
- [Normalization on positive coordinates](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/MatchingCovariance.lean#L21-L32); [matching cardinality and marginal mass](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/Entropy.lean#L105-L137); [`matching_covariance_trace`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/MatchingCovariance.lean#L186-L201).
