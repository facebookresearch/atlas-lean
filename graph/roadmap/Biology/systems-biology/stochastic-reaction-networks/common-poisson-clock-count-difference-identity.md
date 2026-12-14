# Common-Poisson clock count-difference identity

Let $X_1$ and $X_2$ satisfy the random time-change equation in [Integrated reaction intensity is a clock stopping time](integrated-reaction-intensity-is-a-clock-stopping-time.md), using the same independent unit-rate Poisson processes $Y_1,\dots,Y_K$, with nonnegative intensity functions $\lambda_{k,1}$ and $\lambda_{k,2}$, respectively. For $k\in\lbrace1,\dots,K\rbrace$ and $t,s\ge0$, set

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

- [Integrated reaction intensity is a clock stopping time](integrated-reaction-intensity-is-a-clock-stopping-time.md)
- [Poisson clock construction of bounded lattice jump paths](../../../Probability/markov-chains/density-dependent-markov-chains/poisson-clock-construction-on-the-lattice.md)

## Proof depends on

- [Integrated reaction intensity is a clock stopping time](integrated-reaction-intensity-is-a-clock-stopping-time.md)
- Closure of stopping times under minimum and maximum, and monotonicity of a Poisson process, named in the source's justification.
- The compensated time-changed Poisson martingale in the source's discussion following the identity, and the expectation justification at ordered clock stopping times.

## Expansion

- Prove closure of stopping times under minimum and maximum and the monotonicity of a Poisson process.
- Supply the compensated-clock expectation or optional-stopping step at the minimum and maximum of the integrated intensities, including integrability or localization for unbounded clock stopping times.

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, Error analysis of tau-leap simulation methods, Ann. Appl. Probab. 21 (2011), 2226–2262, Section 3.1, Lemma 3.1, equation (3.5), and the centered time-changed martingale discussion at equation (3.6). <https://doi.org/10.1214/10-AAP756>
