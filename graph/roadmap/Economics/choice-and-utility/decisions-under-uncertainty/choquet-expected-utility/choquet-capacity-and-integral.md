# Capacities and the Choquet integral

A capacity is a normalized monotone set function, and the Choquet integral extends expected value from additive probabilities to capacities.

**Setting.** Let $S$ be a nonempty set and $\Sigma$ an algebra of subsets of $S$. A function $\varphi\colon S \to \mathbb{R}$ is *$\Sigma$-measurable* if $\{s \in S : \varphi(s) \ge t\} \in \Sigma$ for every $t \in \mathbb{R}$.

**Definition (capacity).** A *capacity* on $(S, \Sigma)$ is a function $\nu\colon \Sigma \to [0,1]$ with $\nu(\emptyset) = 0$, $\nu(S) = 1$, and $\nu(A) \le \nu(B)$ whenever $A \subseteq B$. It is *convex* if $\nu(A \cup B) + \nu(A \cap B) \ge \nu(A) + \nu(B)$ for all $A, B \in \Sigma$. The *core* of $\nu$ is the set of finitely additive probabilities $P$ on $\Sigma$ with $P(A) \ge \nu(A)$ for every $A \in \Sigma$.

**Definition (Choquet integral).** For a bounded $\Sigma$-measurable $\varphi\colon S \to \mathbb{R}$ the *Choquet integral* of $\varphi$ with respect to $\nu$ is

$$\int \varphi\,d\nu = \int_0^{\infty} \nu(\{s : \varphi(s) \ge t\})\,dt + \int_{-\infty}^{0} \big(\nu(\{s : \varphi(s) \ge t\}) - 1\big)\,dt,$$

where both integrals on the right are Riemann integrals of monotone functions of $t$ that vanish outside a bounded interval.

**Definition (comonotonic functions).** Two functions $\varphi, \psi\colon S \to \mathbb{R}$ are *comonotonic* if $(\varphi(s) - \varphi(t))(\psi(s) - \psi(t)) \ge 0$ for all $s, t \in S$.

## Sources

- David Schmeidler, *Subjective Probability and Expected Utility without Additivity*, *Econometrica* 57(3):571–587, 1989, [doi:10.2307/1911053](https://doi.org/10.2307/1911053), Section 3, p. 578 (nonadditive probability and its integral for finite step functions), pp. 580–581 (the Choquet integral of bounded $\Sigma$-measurable functions), and Proposition, condition (ix) and (x), p. 583 (convexity and the core); Section 2, p. 575 (comonotonicity) (not read; unverified).
- Itzhak Gilboa and Massimo Marinacci, *Ambiguity and the Bayesian Paradigm*, survey, full version of April 2011 (an abridged version appears in D. Acemoglu, M. Arellano, and E. Dekel (eds.), *Advances in Economics and Econometrics: Tenth World Congress*, Vol. I, Cambridge University Press, 2013), [author's copy](https://itzhakgilboa.weebly.com/uploads/8/3/6/3/8363317/gilboa_marinacci_ambiguity_and_the_bayesian_paradigm_full_version.pdf), Section 3.2 (capacities on an algebra, the Choquet integral (14) of a positive bounded measurable function, and comonotonic functions (16)) and Section 3.3 (convexity of a capacity and its core).
