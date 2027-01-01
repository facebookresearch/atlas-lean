# A smooth function on the unit interval with some vanishing derivative at each point is a polynomial there

Let $f : \mathbb{R} \to \mathbb{R}$ be infinitely differentiable on $[0, 1]$,
and suppose that for every $x \in (0, 1)$ there is an integer $n \ge 0$ such that the $n$-th
derivative of $f$ within $[0, 1]$ vanishes at $x$. Then there is a polynomial $p$ with real
coefficients such that $f(x) = p(x)$ for every $x \in [0, 1]$.

No condition is imposed at the endpoints: continuity of $f$ on $[0, 1]$ carries the polynomial
identity from $(0, 1)$ to them. The benchmark's statement, which also requires the condition at
the endpoints $0$ and $1$ (with one-sided derivatives there), is a special case.

Smoothness means infinite differentiability here, not real analyticity: the benchmark's version
of the problem assumed real analyticity, which reduces it to the identity theorem.

## Sources

- MA-ProofBench (L. Pu et al., arXiv:2606.13782), Level II (Real functions; Functions of one variable), problem `ma_proofbench_l2_81`, with the changes above.
