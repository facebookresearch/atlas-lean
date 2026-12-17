# Hartline–Kleinberg–Malekian: Bayesian incentive compatibility via matchings

Any algorithm for a Bayesian multi-parameter setting can be turned into a Bayesian incentive-compatible mechanism by replacing each agent's type with a surrogate chosen through a maximum-weight matching between sampled replica types and surrogate outcomes, losing arbitrarily little expected welfare, and none for explicitly given finite type spaces.

**Theorem (Hartline, Kleinberg and Malekian, 2015).** There are $n$ agents with independent private types $t^\kappa\in T^\kappa$ drawn from distributions $F^\kappa$. An algorithm $A$, possibly randomized, maps type profiles to outcomes in $X$; agent $\kappa$ with type $t$ values outcome $x$ at $v(t,x)\in[0,1]$, and the designer pays a cost $c(x)$. Utilities are quasilinear, and $A^\kappa$ denotes the expected value of agent $\kappa$ under $A$. For a type $s$ of agent $\kappa$, $A(s)$ denotes the outcome distribution when $\kappa$'s type is $s$ and the others' types are drawn from their distributions. A mechanism is Bayesian incentive compatible (BIC) if truthful reporting maximizes each agent's expected utility when the others report truthfully. In the ideal model one can compute exactly the interim values $v(t,A(s))=\mathbb E[v(t,A(s,t^{-\kappa}))]$ over $t^{-\kappa}\sim F^{-\kappa}$. The replica–surrogate matching reduction with parameter $m$ treats each agent separately. Given her reported type $t$, it draws $i^*$ uniformly from $\{1,\dots,m\}$, replicas $r_1,\dots,r_m$ with $r_{i^*}=t$ and the others independent draws from $F^\kappa$, and independent surrogates $s_1,\dots,s_m\sim F^\kappa$. It computes a maximum-weight matching between replicas and surrogate outcomes with weights $v(r_i,A(s_j))$, together with its VCG payments. The agent is assigned the surrogate whose outcome is matched to replica $i^*$ and is charged that replica's VCG payment; $A$ is run on the profile of surrogates.

1. In the ideal model this reduction is BIC, and each surrogate is distributed exactly as $F^\kappa$, so the other agents see an unchanged type distribution.
2. Let $d(t,t')=\sup_x|v(t,x)-v(t',x)|$. For every $r>0$ and every $r$-cover of $T^\kappa$ under $d$ with $\beta$ points, the mechanism $M$ satisfies $M^\kappa\ge A^\kappa-O(r+\sqrt{\beta/m})$. If $T^\kappa$ has doubling dimension $\Delta$, then $m=\Omega(\varepsilon^{-\Delta-2})$ replicas give loss $O(\varepsilon)$. For single-dimensional types ($T^\kappa=[0,1]$, $v(t,x)=t\,x_\kappa$), a replica–replica variant loses at most $1/m$.
3. For finite type spaces given explicitly by their points and probabilities, a replica–surrogate flow variant replaces the matching by a minimum-cost flow that sends each type's probability to the outcomes of the types. In the ideal model it is BIC, satisfies $M\ge A$ with no loss, and runs in time polynomial in the number of types and in $n$. This finite-type reduction was found independently by Bei and Huang.
4. In the black-box model, where $A$ and the distributions are accessed only by sampling and evaluation, interim values must be estimated. Variants with binomial estimates are BIC in single-dimensional settings, and for explicit finite type spaces sampling errors can be corrected to give a BIC reduction in pseudo-polynomial time. For continuous multi-dimensional types the estimated reduction is only $\varepsilon$-BIC.

## Expansion

BIC: for fixed replicas and surrogates, VCG on the bipartite assignment problem makes truthful reporting optimal for the real agent. The weights $v(r_i,A(s_j))$ are her exact interim values because the other agents' surrogates are distributed as their true types, which is distribution preservation; averaging over the random replicas and surrogates preserves the incentive. Distribution preservation follows from deferred decisions: every surrogate is matched to some replica and $i^*$ is uniform. Welfare: the agent's expected value is $1/m$ of the expected weight of the maximum replica-to-surrogate-outcome matching. The expected value under $A$ is $1/m$ of the expected weight of the identity matching from surrogates to their own outcomes, which is at most the maximum surrogate-to-surrogate-outcome matching. Composing a surrogate-to-outcome matching with a matching of replicas to surrogates of minimum total $d$-cost loses at most that cost. A matching that first pairs points within the same cover cell costs $O(2rm+\sqrt{\beta m})$ in expectation, by bounding the $\ell_1$ discrepancy of the cell counts of two independent samples. These are transportation couplings between two independent samples, not identity maps on realized types. The flow variant maximizes expected value over all fractional reassignments of probability mass, so the identity flow certifies $M\ge A$.

Key unstated prerequisites needed before this node is ready for formalization:

- the cyclic-monotonicity (maximum-weight-matching) characterization of Bayesian implementable allocation rules
- VCG payments for bipartite assignment and minimum-cost flow problems
- covering numbers and doubling dimension of the type space under $d$
- the ideal model of exact interim-value access versus the black-box sampling model

## Depends on

- [Prior-weighted Bayesian incentive compatibility](../finite-mechanism-synthesis/is-bic.md)

## Proof depends on

- [Prior-weighted Bayesian incentive compatibility](../finite-mechanism-synthesis/is-bic.md)
- [Truthfulness of VCG for combinatorial auctions](../combinatorial-auctions/allocate-truthful.md)

## Sources

- Jason D. Hartline, Robert Kleinberg and Azarakhsh Malekian, "Bayesian incentive compatibility via matchings", Games and Economic Behavior 92, 2015, pp. 401–429, [https://doi.org/10.1016/j.geb.2015.02.002](https://doi.org/10.1016/j.geb.2015.02.002) (main results).
- Jason D. Hartline, Robert Kleinberg and Azarakhsh Malekian, "Bayesian incentive compatibility via matchings", Proceedings of the Twenty-Second Annual ACM-SIAM Symposium on Discrete Algorithms (SODA 2011), 2011, pp. 734–747, [https://doi.org/10.1137/1.9781611973082.58](https://doi.org/10.1137/1.9781611973082.58) (Section 2 with Theorem 2.1; Section 3 with Definitions 3.1, 3.2, 3.6, 3.8 and 3.10, Lemmas 3.3–3.5 and 3.7, Theorems 3.1–3.4 and Corollary 3.1; Section 4 with Theorem 4.1 and the introduction for the black-box results).
