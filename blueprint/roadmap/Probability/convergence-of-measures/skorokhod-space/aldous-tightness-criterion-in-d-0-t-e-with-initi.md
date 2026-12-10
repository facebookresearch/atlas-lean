# Aldous tightness criterion in D([0,T],E) with initial and compact-containment conditions

Let $(E,r)$ be a Polish space, $T>0$, and for each $n$ let $X^n$ be a process with paths in the [Skorokhod space](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md) $D([0,T],E)$, adapted to a filtration $(\mathcal F^n_t)$. Assume:

1. the laws of $X^n_0$ are tight;
2. compact containment: for every $\varepsilon>0$ there is a compact $K\subseteq E$ with $P(X^n_t\in K\text{ for all }t\le T)\ge1-\varepsilon$ for all $n$;
3. Aldous's condition: for all $(\mathcal F^n_t)$-stopping times $\tau_n$ with values in $[0,T]$ and all deterministic constants $\delta_n\ge0$ with $\delta_n\to0$, $r\bigl(X^n_{(\tau_n+\delta_n)\wedge T},X^n_{\tau_n}\bigr)\to0$ in probability.

Then the laws of $X^n$ are tight in $D([0,T],E)$. If moreover $\sup_{0<t\le T}r(X^n_t,X^n_{t-})\to0$ in probability, every limit law is concentrated on $C([0,T],E)$.

Condition 2 implies condition 1. Neither can be dropped in favour of condition 3 alone: $X^n_t=n$ in $E=\mathbb R$ has zero increments and no jumps but is not tight. On a compact $E$ condition 2 is automatic, and for processes started at a fixed point (such as partial-sum processes started at $0$) condition 1 is automatic.

## Depends on

- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof depends on

- [D([0,T],E) is Polish for Polish E](d-0-t-e-is-polish-for-polish-e.md)
- [Tightness in $D([0,T],E)$ from compact containment and the modulus $w'$](tightness-in-d-via-the-modulus-w-prime.md)
- [C-tightness: tight laws with vanishing maximal jumps have continuous limit points](c-tightness-criterion.md)

## Expansion

**Uniform forward-lag bound.** For each $\varepsilon>0$, justify the bound needed from condition 3:

$$
\lim_{\eta\downarrow 0}\limsup_{n\to\infty}
\sup_{\substack{\tau\text{ an }(\mathcal F^n_t)\text{-stopping time},\ 0\le\tau\le T\\0\le h\le\eta,\ h\text{ deterministic}}}
P\bigl(r(X^n_{(\tau+h)\wedge T},X^n_\tau)>\varepsilon\bigr)=0.
$$

If this bound fails, choose strictly increasing indices $n_j$, stopping times for those indices, and deterministic lags $h_j\to0$ with probabilities bounded away from zero. Fill the unused indices with the zero time and zero lag. The resulting sequence would contradict condition 3. This selection does not give a uniform bound over arbitrary random lags.

**Bridge to the compact-interval modulus.** Starting from the deterministic-lag bound with exactly the stated filtrations, justify the estimate for the [half-open modulus $w'$](tightness-in-d-via-the-modulus-w-prime.md) under compact containment. The choice $\nu=(\tau+h)\wedge T$ does not cover all pairs of stopping times $\tau\le\nu\le\tau+\eta$ in a two-stopping-time test. No passage to that test, to a half-line result, or to a narrower state space is assumed here.

In proving the bound, check oscillation on the last interval before $T$. A jump at $T$ itself is different from interior jumps whose times approach $T$. The half-open last interval excludes the value at $T$; the [endpoint-aware finite-valued modulus](endpoint-aware-modulus-w-t-of-finite-valued-cadl.md) uses a closed last interval and counts that value. Do not substitute one for the other without a separate estimate. Evaluation at $T$ in the compact-interval J1 space is continuous because its time changes fix $T$. This does not establish continuity of restriction to $[0,T]$ from the half-line Skorokhod space.

**Continuity of limit points.** After proving tightness, use the [maximal-jump criterion](c-tightness-criterion.md) with the additional jump bound over $0<t\le T$. Aldous's increment test alone is not the jump bound. Keep the constant escaping-path example and the automatic initial and compact-state-space cases in view.

The remaining proof obligation is the fixed-horizon, Polish-space modulus estimate from the deterministic clipped test. The cited variants below do not establish that step in this generality.

## Sources

- D. Aldous, *Stopping times and tightness*, Annals of Probability 6 (1978), 335–340 (original reference for the criterion).
- R. J. Williams, [*Stochastic Models of Complex Networks*](https://mathweb.ucsd.edu/~williams/courses/m28917/app.pdf), UCSD course notes, October 20, 2008, Appendix A.5.2, Theorem A.11 (pp. 10–11). This is the Euclidean half-line statement: for each horizon it uses a sup-norm bound and deterministic positive lags at finitely valued bounded stopping times of the natural filtration, without terminal clipping. Appendix A.4.2 (p. 9) gives the associated half-line modulus criterion; Proposition A.12 concerns a uniform modulus rather than the separate maximal-jump argument.
- F. Coquet and S. Toldo, [*Convergence of values in optimal stopping and convergence of optimal stopping times*](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/288/288-803-1-PB.pdf), Electronic Journal of Probability 12 (2007), paper 8, pp. 207–228. The setting (p. 209) is real-valued on $[0,T]$, and §2.1, equation (1) (p. 210), tests pairs $\sigma\le\nu\le\sigma+\eta$ of stopping times bounded by $T$ in the natural filtration. This is the convention used there, not a proof of the deterministic-lag criterion above.
- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Chapter 3 (background on compact containment).
