# Revelation principle for ex-post Nash implementation

Let each agent $i$ have a type $\theta_i \in \Theta_i$ and a private-value utility $u_i(\theta_i, \cdot)$ on outcomes $(a', p')$, an alternative $a'$ with a payment vector $p'$. Consider the indirect mechanism whose outcome at the action profile $x$ is $(a(x), \mathrm{pay}(x))$, and suppose that it implements the social choice function $f$ in the [ex-post Nash equilibrium](game-with-incomplete-information-dominant-strategy-and-ex-post-nash-equilibria.md) $s$: $a(s(t)) = f(t)$ for every type profile $t$, where $s(t) = (s_j(t_j))_j$. Let $d$ be the direct mechanism $d(t) = (a(s(t)), \mathrm{pay}(s(t)))$. Then:

1. truthful reporting is an ex-post Nash equilibrium of $d$;
2. $d$ is [dominant-strategy incentive compatible](../revelation-principle/is-dominant-strategy-incentive-compatibl.md);
3. $d$ implements $f$, and charges the equilibrium payments $\mathrm{pay}(s(t))$, at every type profile $t$;
4. the direct mechanism on reported utility functions, in which each agent $i$ reports a utility function $u_i(\theta_i, \cdot)$ of one of its types and which plays $d$ at a type profile with the reported utility functions (one type chosen for each utility function), is dominant-strategy incentive compatible;
5. for finitely many agents with finitely many types each, $s$ is a [Bayesian Nash equilibrium](../revelation-principle/is-bayes-nash.md) of the indirect mechanism for every prior on type profiles.

## Sources

- Noam Nisan, "Introduction to Mechanism Design (for Computer Scientists)", Chapter 9 of *Algorithmic Game Theory*, Cambridge University Press, 2007, Corollary 9.26 and its proof, with Definitions 9.14, 9.15 and 9.24, and §9.6.1 for the Bayesian clause (Corollary 1.26, Definitions 1.14, 1.15 and 1.24 and §1.6.1 in the author's preprint). Corollary 9.26 is stated for quasilinear mechanisms, with incentive compatibility of direct mechanisms on valuations, and the Bayesian remark for independent priors on the type sets; the general utilities, the incentive compatibility on reported utility functions and the priors on type profiles, correlated ones included, are derived here.
- Partha Dasgupta, Peter Hammond and Eric Maskin, "The Implementation of Social Choice Rules: Some General Results on Incentive Compatibility", The Review of Economic Studies, 1979.
