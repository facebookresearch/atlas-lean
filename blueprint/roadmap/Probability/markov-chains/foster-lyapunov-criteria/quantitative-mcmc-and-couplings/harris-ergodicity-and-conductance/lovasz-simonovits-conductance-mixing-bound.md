# Lovász–Simonovits s-conductance mixing bound

For a lazy reversible Markov chain started from an $M$-warm distribution, the total-variation distance to stationarity after $t$ steps decays geometrically at rate $1 - \frac{1}{2}\Phi_s^2$ up to an additive warm-start truncation error $M s$.

Let $P$ be a lazy Markov transition kernel on $(\mathcal{X}, \mathcal{B})$ (meaning $P(x, \{x\}) \ge 1/2$ for all $x \in \mathcal{X}$, or $P = \frac{1}{2}(I + K)$ for a Markov kernel $K$) that is reversible with respect to its invariant probability measure $\pi$. Let $\mu_0$ be an $M$-warm initial distribution ($M \ge 1$) and fix $s \in (0, 1/2)$ with $s$-conductance $\Phi_s > 0$. Then for every integer $t \ge 0$,

$$
\|\mu_0 P^t - \pi\|_{\mathrm{TV}} \le M s + M \left(1 - \frac{\Phi_s^2}{2}\right)^t.
$$

In particular, given $\varepsilon \in (0, 1)$ and choosing $s = \varepsilon / (2M) \in (0, 1/2)$, the chain reaches total-variation error at most $\varepsilon$ within $t \ge \lceil (2 / \Phi_s^2) \log(2M / \varepsilon) \rceil$ steps.

## Proof sketch

Define the concave profile $h_t(u) = \sup\{\int g \, d(\mu_0 P^t) - u : g : \mathcal{X} \to [0, 1] \text{ measurable}, \, \int g \, d\pi = u\}$ over fractional sets of stationary mass $u \in [0, 1]$ (which handles possible atoms of $\pi$). Laziness and reversibility imply the averaging inequality $h_{t+1}(u) \le \frac{1}{2}(h_t(u - \Delta) + h_t(u + \Delta))$ with step $\Delta = 2 \Phi_s \min(u - s, 1 - u - s)$ for $u \in (s, 1 - s)$. Comparing against the barrier $H_t(u) = M s + M \sqrt{\min(u - s, 1 - u - s)} \, (1 - \Phi_s^2/2)^t$ on $[s, 1 - s]$ by induction on $t$ yields $h_t(u) \le H_t(u)$ and hence the total-variation bound.

## Depends on

- [s-Conductance and M-warm initial distributions](s-conductance-and-warm-start-mixing.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)
- [Distance to stationarity and total-variation mixing time](../../../mixing-time-bounds/coupling-and-total-variation-mixing/distance-to-stationarity-and-mixing-time.md)

## Proof depends on

- [s-Conductance and M-warm initial distributions](s-conductance-and-warm-start-mixing.md)
- [Total variation distance between finite measures](../../../../convergence-of-measures/total-variation-distance/total-variation-dist.md)

## Sources

- L. Lovász and M. Simonovits, *Random walks in a convex body and an improved volume algorithm*, Random Structures & Algorithms 4(4) (1993), 359–412, Lemma 1.4 and Corollary 1.5, [DOI:10.1002/rsa.3240040402](https://doi.org/10.1002/rsa.3240040402).
