# Regret and oracle-call bounds for ILOVETOCONBANDITS

Consider the i.i.d. contextual bandit with policy class $\Pi$, $0<\delta<1$ and fixed integer endpoints $0=\tau_0<\tau_1<\cdots$.
The epoch length condition is $\tau_{m+1}-\tau_m=O(\tau_m)$; the analysis takes $\tau_1=O(1)$ and $\tau_{m+1}\le 2\tau_m$ for $m\ge1$.

ILOVETOCONBANDITS starts with $Q_0=0$ and any $\pi_0\in\Pi$. At $\tau_m$ for $m\ge1$, after observing the chosen reward, it solves (OP) for $Q_m$ with parameter $\mu_m$ and history $H_{\tau_m}$.
For $\tau_m<t\le\tau_{m+1}$ it samples $a_t$ at $x_t$ with probabilities

$$
\widetilde Q_m=Q_m+\left(1-\sum_{\pi\in\Pi}Q_m(\pi)\right)e_{\pi_{\tau_m}},\qquad
p_t(a)=\widetilde Q_m^{\mu_m}(a\mid x_t),
$$

where $e_\pi$ puts unit mass on $\pi$ and $\pi_{\tau_m}$ maximizes estimated reward for $m\ge1$.
For the first epoch the long version uses $\mu_0=1/(2K)$ (proof of Lemma 14); the formula at positive endpoints is undefined at zero.

Here $\widetilde O$ hides logarithmic factors in $T$, $K$ and $\ln(|\Pi|/\delta)$.

**Regret.** For a horizon $T\ge1$, assuming (OP) is solved whenever called, Theorem 2 states that with probability at least $1-\delta$,

$$
\operatorname{Reg}_T\le O\left(\sqrt{KT\ln(T|\Pi|/\delta)}+K\ln(T|\Pi|/\delta)\right).
$$

**Coordinate descent from zero.** At an endpoint $t=\tau_m$, Theorem 3 states that coordinate descent started with every policy weight zero halts with a solution of (OP) after at most

$$
\frac{4\ln(1/(K\mu_m))}{\mu_m}
$$

iterations; the argument after Lemma 7 bounds by this number the passes that increase a coordinate. With the arg max oracle implementation, the number of AMO queries in one run is the number of passes plus one, and the number of passes is the number of coordinate increases plus one.

**Doubling epochs.** With $\tau_m=2^{m-1}$ and coordinate descent started from zero at each endpoint, Lemma 2 states that the total number of AMO queries over $T$ rounds is

$$
\widetilde O\left(\sqrt{\frac{KT}{\ln(|\Pi|/\delta)}}\right).
$$

For comparison, §3.3 gives $\widetilde O(\sqrt{KT^3/\ln(|\Pi|/\delta)})$ queries when coordinate descent runs from zero every round ($\tau_m=m$).

**Warm starts.** Take $\tau_1=3$, $\tau_2=5$ and $\tau_m=m^2$ for $m\ge3$. At $\tau_m$ start coordinate descent at $Q_{m-1}$.
Lemma 3 states that with high probability the algorithm makes $\widetilde O(\sqrt{KT/\ln(|\Pi|/\delta)})$ AMO calls over $T$ rounds, spread over $O(\sqrt T)$ runs of coordinate descent.

**Potential.** At endpoint $t=\tau_m>0$, put $\mu=\mu_m$ and let $U$ be uniform on $A$. For nonnegative weights $Q$ of mass at most one, §5 uses

$$
\Phi_m(Q)=t\mu\left(
\frac{\sum_{i=1}^t\operatorname{RE}(U\Vert Q^\mu(\cdot\mid x_i))}{t(1-K\mu)}
+\frac{1}{2K}\sum_{\pi\in\Pi}Q(\pi)b_\pi\right),
$$

where, for a vector $q$ with positive entries indexed by $A$,

$$
\operatorname{RE}(U\Vert q)=\sum_{a\in A}\bigl(U(a)\ln(U(a)/q(a))+q(a)-U(a)\bigr).
$$

## Expansion

- Establish feasibility at termination, nonincrease of $\Phi_m$ under rescaling and a drop of at least $t\mu^2/(4(1-K\mu))$ on each coordinate update (Lemmas 5-7), and derive the iteration bound of Theorem 3 from the initial potential.
- Sum the iteration bound over the doubling epochs for Lemma 2, counting the query before each loop and the final pass.
- Bound the variance of the inverse propensity scores and compare empirical and population averages of reciprocal action probabilities.
- Obtain simultaneous reward deviations by Freedman's inequality and compare estimated and true policy regrets across epochs.
- Sum the epoch regret bounds, accounting for smoothing, and control the difference from realized regret.
- Bound the increase of the potential between epochs and count warm-start updates and oracle queries, including the initial capped regime.

## Depends on

- [Policy classes and the arg max oracle for i.i.d. contextual bandits](policy-class-and-arg-max-oracle.md)
- [The policy optimisation problem in ILOVETOCONBANDITS](smoothed-policy-optimization.md)
- [Coordinate descent for the bandit policy constraints](bandit-coordinate-descent.md)
- [Oracle calls per pass of bandit coordinate descent](arg-max-calls-per-pass.md)

## Proof depends on

- [Azuma's inequality](../../../../../../Probability/concentration-inequalities/azuma-s-inequality/azuma-inequality.md)
- Freedman's inequality for martingale differences (long version, Lemma 9).
- The feasibility, rescaling and coordinate decrease bounds and the bound on the total increase between epochs (Lemmas 5-8).

## Sources

- A. Agarwal, D. Hsu, S. Kale, J. Langford, L. Li and R. E. Schapire, [*Taming the Monster: A Fast and Simple Algorithm for Contextual Bandits*](https://proceedings.mlr.press/v32/agarwalb14.pdf), ICML 2014, PMLR 32(2), pp. 1638-1646, §1, footnote 1, §§2.1-2.4, §3, Algorithm 1 and Theorem 2, §3.1, Theorem 3, §3.3, Lemma 2, §3.4, Lemma 3, and §§4-5.1, Lemmas 5-8 (proof outlines).
- The same authors, [*Taming the Monster: A Fast and Simple Algorithm for Contextual Bandits*](https://arxiv.org/pdf/1402.0555v2), long version, arXiv:1402.0555v2 (2014), Algorithm 1, Theorems 2-3, Lemmas 2-3, Appendix A, Algorithm 4, Appendices B-C (especially Lemmas 9-17) and D.1-D.5 for the analysis.
