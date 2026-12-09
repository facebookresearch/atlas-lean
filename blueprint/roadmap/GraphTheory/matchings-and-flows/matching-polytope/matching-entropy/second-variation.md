# Second variation at a barrier-deficit maximizer

On the labelled perfect-matching polytope $P$ of a finite loopless multigraph, write $F(x)=-\sum_e x_e\log x_e$ and let $H(x)$ be the maximum law entropy at $x$, with natural logarithms and $0\log 0=0$. Fix a real $m>0$. Suppose $x\in P$ maximizes $D_m(y)=F(y)-H(y)-8m(1-\exp(-F(y)/m))$ over $P$. Take any entropy-maximizing matching law with marginals $x$, and let $C$ be its centered indicator covariance normalized by $\sqrt{x_e}$ on $S=\{e:x_e>0\}$. For every real vector $u\in\mathbb R^S$,

$$
\bigl(8\exp(-F(x)/m)-1\bigr)\lVert Cu\rVert_2^2+u^{\mathsf T}Cu\le0.
$$

This applies in particular at a hypothetical positive maximum of $D_m$; the inequality itself needs no assumption on the sign of that maximum.

## Depends on

- [An entropy-maximizing law at fixed matching marginals](maximizing-law.md)
- [Attainment of the maximum barrier deficit](maximum-barrier-deficit.md)
- [Positive semidefiniteness and trace of the normalized matching covariance](covariance-trace.md)

## Proof sketch

Let $a_M=b_M^{\mathsf T}u$, where $b_M$ is the normalized centered indicator vector. The perturbed weights $p_M(1+t a_M)$ form a probability law for sufficiently small $|t|$: the score has mean zero. Compare the actual deficit at the perturbed marginal with its value at $x$, using the entropy dual bound along this path. The normalized marginal velocity is $Cu$, and the mean square score is $u^{\mathsf T}Cu$. The second-derivative inequality also contains a squared derivative of $F$ with nonnegative coefficient. Dropping that term gives the displayed bound.

## Sources

- [Feasible score perturbation and second variation of the actual deficit](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/SecondVariation.lean#L21-L107).
- [Score and covariance action](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/MatchingCovariance.lean#L145-L184); [`matching_covariance_second_variation`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Combinatorics/PerfectMatching/MatchingCovariance.lean#L203-L243).
