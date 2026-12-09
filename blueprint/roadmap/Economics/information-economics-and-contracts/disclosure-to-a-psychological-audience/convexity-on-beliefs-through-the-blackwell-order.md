# Convexity on beliefs through the Blackwell order

In [an agent with psychological preferences](agent-with-psychological-preferences.md), let $f : \Delta \Theta \to \mathbb{R}$ be bounded and measurable, and suppose that $\Theta$ is finite or that $f$ is continuous. Then the following are equivalent:

1. $\int f\, dp \ge f(\nu)$ for every $\nu \in \Delta \Theta$ and every $p \in \mathcal R(\nu)$;
2. $\int f\, dp \ge \int f\, dq$ for every $\mu' \in \Delta \Theta$ and all $p, q \in \mathcal R(\mu')$ with $p$ a mean-preserving spread of $q$;
3. $\int f\, dp \ge \int f\, dq$ for all $p, q \in \mathcal R(\mu)$ with $p \succeq_B q$;
4. $f$ is convex.

## Proof sketch

*From 1 to 2.* If $p(S) = \int r(S \mid t)\, dq(t)$ with $r(\cdot \mid t) \in \mathcal R(t)$, then $\int f\, dp = \int \int f\, dr(\cdot \mid t)\, dq(t) \ge \int f\, dq$ by 1. *From 2 to 3* is the case $\mu' = \mu$.

*From 3 to 4.* Suppose $\gamma = (1 - \lambda)\zeta + \lambda\eta$ with $\lambda \in (0, 1)$ and $f(\gamma) < (1 - \lambda) f(\zeta) + \lambda f(\eta)$, and suppose $\epsilon\gamma \le \mu$ for some $\epsilon \in (0, 1)$. Put $\nu = (\mu - \epsilon\gamma)/(1 - \epsilon) \in \Delta \Theta$, $q = (1 - \epsilon)\delta_\nu + \epsilon\delta_\gamma$ and

$$
p = (1 - \epsilon)\delta_\nu + \epsilon(1 - \lambda)\delta_\zeta + \epsilon\lambda\delta_\eta.
$$

Both lie in $\mathcal R(\mu)$, $p \succeq_B q$ (split the mass at $\gamma$), and

$$
\int f\, dp - \int f\, dq = \epsilon[(1 - \lambda) f(\zeta) + \lambda f(\eta) - f(\gamma)] < 0,
$$

contradicting 3. If $\Theta$ is finite, $\epsilon = \min_\theta \mu(\theta)$, made smaller than $1$, works for every $\gamma$, because $\mu$ has full support. If $f$ is continuous, it suffices that the set $M$ of $\gamma$ with $\epsilon\gamma \le \mu$ for some $\epsilon > 0$ is convex and dense in $\Delta \Theta$: approximate $\zeta$ and $\eta$ by $\zeta_n, \eta_n \in M$, so $\gamma_n = (1 - \lambda)\zeta_n + \lambda\eta_n \in M$, and the strict inequality survives for large $n$ by continuity. Convexity of $M$ is clear. For density, fix a metric on $\Theta$. For each radius $s > 0$, $\theta \mapsto \mu(B(\theta, s))$ is lower semicontinuous and positive by full support, so it has a positive minimum $m_s$ on the compact $\Theta$. For open $V$ the map $\theta \mapsto \mu(V \cap B(\theta, s))$ is lower semicontinuous, and the Borel sets $A$ for which $\theta \mapsto \mu(A \cap B(\theta, s))$ is measurable form a λ-system containing the π-system of open sets, so these maps are measurable for every Borel $A$. Then

$$
\gamma_s = \int \mu(\cdot \cap B(\theta, s))/\mu(B(\theta, s))\, d\gamma(\theta)
$$

is a well-defined probability measure; it has density at most $1/m_s$ with respect to $\mu$, so it lies in $M$, and for continuous $g$ on $\Theta$,

$$
|\int g\, d\gamma_s - \int g\, d\gamma| \le \sup\{|g(x) - g(\theta)| : d(x, \theta) < s\} \to 0
$$

as $s \to 0$ by uniform continuity.

*From 4 to 1* is Jensen's inequality for the barycenter: every $p \in \mathcal R(\nu)$ has barycenter $\nu$ in the sense that $\int \kappa(\hat\Theta)\, dp(\kappa) = \nu(\hat\Theta)$ for every Borel $\hat\Theta$. When $p$ has finite support, $\nu$ is the corresponding convex combination of the points of the support, and the step is [the finite Jensen inequality](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md) applied to the concave function $-f$ on the convex set $\Delta \Theta$, which needs no continuity. For general $p$ the step needs Jensen's inequality $f(\nu) \le \int f\, dp$ for a convex $f$ on $\Delta \Theta$ and a probability measure $p$ on $\Delta \Theta$ with barycenter $\nu$, in the two cases of the hypothesis: $\Theta$ finite with $f$ bounded and measurable, where $\Delta \Theta$ is a simplex and $f$ may be discontinuous at its boundary, and $f$ continuous on the compact convex metrizable set $\Delta \Theta$.

## Depends on

- [An agent with psychological preferences](agent-with-psychological-preferences.md)

## Proof depends on

- [Finite Jensen inequality for concave functions](../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Sources

- E. Lipnowski and L. Mathevet, "Disclosure to a psychological audience", *American Economic Journal: Microeconomics* 10(4) (2018), 67–93, <https://doi.org/10.1257/mic.20160247>: Appendix, Lemma 3 with its proof, and Lemma 2 (the density of $M$), which the source proves with the Krein–Milman theorem; this page gives a direct argument for the density. Read in the published version.
