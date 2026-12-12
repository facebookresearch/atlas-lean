# Cai–Daskalakis–Weinberg: reduction from revenue to virtual-welfare maximization

For additive bidders with independent finite-support type distributions and arbitrary feasibility constraints, an ε-BIC mechanism with expected revenue within additive ε of the optimum can be computed and run with high probability in polynomial time given a black box for the VCG allocation rule; its allocation rule is a distribution over virtual VCG rules.

**Theorem (Cai, Daskalakis and Weinberg, 2012).** There are $n$ items and $m$ additive bidders; bidder $i$ has a type (a value vector) $t_i \in [0,1]^n$ drawn from a distribution $\mathcal D_i$ with finite support $T_i$, the $t_i$ are independent across bidders, and $\mathcal F$ is an arbitrary set system of feasible allocations of items to bidders. Let $\ell$ bound the bit complexity of the support points and of their probabilities, and let $A_{\mathcal F}$ be an algorithm implementing the VCG allocation rule for $\mathcal F$ (on input weight vectors, which may be negative, it returns a feasible allocation of maximum total weight). A *virtual VCG allocation rule* is given by maps $f_i : T_i \to \mathbb R^n$ and runs $A_{\mathcal F}$ on the virtual types $(f_1(t_1), \dots, f_m(t_m))$; it is *simple* if this maximum-weight allocation is always unique.

1. (characterization) For any finite-support, possibly correlated type distribution, every feasible reduced form (interim allocation probabilities) is the reduced form of a distribution over at most $n \sum_i |T_i| + 1$ simple virtual VCG allocation rules.
2. (reduction) For all $\varepsilon, \eta > 0$, given $\mathcal D_1, \dots, \mathcal D_m$ and black-box access to $A_{\mathcal F}$, an algorithm outputs, with probability at least $1 - \eta$, a mechanism that is $\varepsilon$-BIC and interim individually rational and whose expected revenue is at least $\mathrm{OPT} - \varepsilon$, where $\mathrm{OPT}$ is the optimal expected revenue of the problem MDMDP (over all, possibly randomized, BIC mechanisms with allocations in $\mathcal F$). Its running time is polynomial in $\ell, m, n, \max_i |T_i|, 1/\varepsilon, \log(1/\eta)$ and the running time of $A_{\mathcal F}$ on inputs of bit complexity $\mathrm{poly}(n \sum_i |T_i|, \log(1/\varepsilon), \log\log(1/\eta), \ell)$; the output mechanism's allocation rule is a distribution over simple virtual VCG allocation rules and can be run within the same time bound.

Here $\varepsilon$-BIC means that misreporting gains a bidder at most $\varepsilon v_{\max} \max(1, \sum_j \pi_{ij}(\tau_i'))$ in expected utility, where $v_{\max}$ is the largest value in the support and $\pi_{ij}(\tau_i')$ the interim probability that the misreported type receives item $j$; $0$-BIC is BIC. When $\mathcal F$ is not downward closed, $A_{\mathcal F}$ must accept negative weights.

## Expansion

For finite support the feasible reduced forms form a convex polytope (Proposition 1 of the extended version). Maximizing a linear objective $\vec w \cdot \vec\pi$ over it is achieved by the virtual VCG rule whose weights are $w_{ij}(A)/\Pr[t_i = A]$ (Lemma 1), and every corner is the reduced form of a simple virtual VCG rule (Proposition 2; ties in $A_{\mathcal F}$ are broken by a fixed consistent rule, such as the lexicographic rule of the source). Item 1 then follows from Carathéodory's theorem, since the polytope lies in dimension $n \sum_i |T_i|$. Revenue maximization is a linear program in reduced forms and interim payments with incentive constraints; it is solved with the ellipsoid method using a separation oracle for the reduced-form polytope, which the equivalence of separation and optimization reduces to calls to $A_{\mathcal F}$, and a geometric decomposition algorithm turns the optimal reduced form into an explicit distribution over virtual VCG rules.

Exact computation of reduced forms needs expectations over exponentially many type profiles, so the algorithm replaces the type distribution by an empirical distribution of polynomially many samples; with high probability the two reduced-form polytopes are within $\varepsilon$ in sup norm (Theorem 4 of the extended version), and this approximation is the source of the $\varepsilon$-BIC relaxation, the additive revenue loss and the failure probability $\eta$.

Key unstated prerequisites needed before this node is ready for formalization:

- Reduced forms of Bayesian mechanisms and the polytope of feasible reduced forms for a set system $\mathcal F$.
- Bit-complexity bounds on corners of that polytope, and the ellipsoid method with a separation oracle and the equivalence of separation and optimization.
- The sampling lemma comparing reduced-form polytopes for the true and the empirical distributions, with its failure probability.
- The linear program for revenue maximization with BIC and interim IR constraints, and the $\varepsilon$-BIC definition.

## Depends on

- [Lagrangian duality upper bounds revenue by virtual welfare under flows](../optimal-auctions-and-virtual-valuations/multi-item-revenue-maximization/duality-virtual-welfare-revenue-bound.md)

## Proof depends on

- [Lagrangian duality upper bounds revenue by virtual welfare under flows](../optimal-auctions-and-virtual-valuations/multi-item-revenue-maximization/duality-virtual-welfare-revenue-bound.md)
- [Myerson's optimal auction (regular case)](../optimal-auctions-and-virtual-valuations/integral-sum-pay-le-optimal.md)

## Sources

- Yang Cai, Constantinos Daskalakis and S. Matthew Weinberg, "Optimal Multi-dimensional Mechanism Design: Reducing Revenue to Welfare Maximization", *2012 IEEE 53rd Annual Symposium on Foundations of Computer Science (FOCS 2012)*, 2012, 130–139, [https://doi.org/10.1109/FOCS.2012.88](https://doi.org/10.1109/FOCS.2012.88) (main results).
- Yang Cai, Constantinos Daskalakis and S. Matthew Weinberg, "Optimal Multi-Dimensional Mechanism Design: Reducing Revenue to Welfare Maximization", extended version, [arXiv:1207.5518v1](https://arxiv.org/abs/1207.5518v1) (problem MDMDP in Section 1; Definitions 1–2 and Theorem 1 in Section 3; Theorems 4–5 and Remark 1 in Section 5; Theorem 6 in Section 6; Definitions 6–7 in Appendix A; numbering of this version).
