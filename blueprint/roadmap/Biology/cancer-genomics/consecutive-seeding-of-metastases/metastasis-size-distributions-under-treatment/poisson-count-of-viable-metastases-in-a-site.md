# Poisson count of viable metastases in a site

This page concerns how many viable metastases a given secondary site holds at some age, and how likely the site is to hold any. The setting is a mechanistic model of metastasis shedding by a primary tumor that is resected when treatment starts.

**Model.** Time is measured from disease onset at age $T$. The primary tumor size is $\Phi(t) = \Phi_0(t)$ for $0 \le t \le V - T$ and $\Phi(t) = \Phi_1(t-(V-T))\,\Phi_0(V-T)$ afterwards, where treatment starts at age $V$, $\Phi_0$ is continuous, strictly increasing with $\Phi_0(0) = 1$, and $\Phi_1 \equiv 0$ for a resected, non-recurrent primary. Metastases are shed by an inhomogeneous Poisson process with rate $\mu(t) = \alpha\,\Phi(t)^\theta\,\mathbf 1[t \le V - T]$ ($\alpha > 0$, $\theta \ge 0$): the formation of new metastases stops at the resection of the non-recurrent primary, so $\mu(t) = 0$ for $t > V - T$ (also when $\theta = 0$). Each founds a viable metastasis in a given site independently with probability $q$, and after an i.i.d. latency with density $f$ and distribution function $F$ it starts growing from one cell. A viable metastasis is counted in the site at age $t > T$ once its growth has started by that age. Metastases do not seed further metastases.

**Theorem.** For a primary tumor resected at age $V$, the total number of viable metastases in the site at age $t$ is Poisson with mean

$$E(t) = q\alpha\int_0^{\min\{t-T,\,V-T\}} \Phi(s)^\theta\, F(t-T-s)\,ds,$$

so the probability of having at least one is $1 - e^{-E(t)}$.

## Depends on

- [Poisson process](../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Inhomogeneous Poisson processes by a deterministic time change](../../../../Probability/point-processes/poisson-processes/inhomogeneous-poisson-processes-by-deterministic.md)

## Proof depends on

- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)

## Expansion

Thinning by $q$ and independent delays by the latency keep the inception process Poisson, with intensity $\lambda(t) = \int_0^t q\mu(s) f(t-s)\,ds$.

## Sources

- L. Hanin, M. Zaider, "Effects of surgery and chemotherapy on metastatic progression of prostate cancer: evidence from the natural history of the disease reconstructed through mathematical modeling", Cancers 3:3632–3660 (2011), Section 4 (Eqs (9)–(10)), <https://doi.org/10.3390/cancers3033632>, PMCID PMC3759214.
