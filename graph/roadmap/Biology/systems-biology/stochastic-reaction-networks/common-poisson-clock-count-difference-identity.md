# Common-Poisson clock count-difference identity

Let $Y_1,\dots,Y_K$ be independent [unit-rate Poisson processes](../../../Probability/point-processes/poisson-processes/is-poisson-process.md) and let $\nu_1,\dots,\nu_K\in\mathbb Z^d$. For $i=1,2$, let $\lambda_{1,i},\dots,\lambda_{K,i}:\mathbb R^d\to[0,\infty)$ be intensity functions, and let $X_i$, with deterministic $X_i(0)$, satisfy

$$
X_i(t)=X_i(0)+\sum_{j=1}^K\nu_j
Y_j\left(\int_0^t\lambda_{j,i}(X_i(r)) dr\right),\qquad t\ge0.
$$

For $k\in\lbrace1,\dots,K\rbrace$ and $t,s\ge0$, set

$$
\tau_{k,1}(t)=\int_0^t\lambda_{k,1}(X_1(r)) dr,\qquad
\tau_{k,2}(s)=\int_0^s\lambda_{k,2}(X_2(r)) dr.
$$

Writing $E$ for expectation, the common-clock counts satisfy

$$
E\left|Y_k(\tau_{k,1}(t))-Y_k(\tau_{k,2}(s))\right|
=
E\left|\tau_{k,1}(t)-\tau_{k,2}(s)\right|.
$$

## Depends on

- [Poisson process](../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Poisson clock construction of bounded lattice jump paths](../../../Probability/markov-chains/density-dependent-markov-chains/poisson-clock-construction-on-the-lattice.md)

## Proof depends on

- [Integrated reaction intensity is a clock stopping time](integrated-reaction-intensity-is-a-clock-stopping-time.md)

## Expansion

- Prove that the minimum and the maximum of two stopping times are stopping times (used without proof in §3.1, proof of Lemma 3.1).
- Prove that for stopping times $\sigma\le\rho$ of $(\mathcal F^k_u)_{u\ge0}$, $E[Y_k(\rho)-Y_k(\sigma)]=E[\rho-\sigma]$ (§3.1, at equation (3.6)).

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, Error analysis of tau-leap simulation methods, Ann. Appl. Probab. 21 (2011), 2226–2262, Section 3.1, Lemma 3.1, equation (3.5), and the centered time-changed martingale discussion at equation (3.6). <https://doi.org/10.1214/10-AAP756>
