# Temporal lotteries and the recursive utility model

Temporal lotteries describe risky consumption paths in which uncertainty resolves over time, so that a preference can distinguish when, and not only whether, a risk is resolved.

**Setting (finite horizon).** Fix an integer $T \ge 1$ and nonempty sets $Z_1, \dots, Z_T$ of period consumptions. For a nonempty set $Y$ let $\Delta(Y)$ be the set of simple lotteries on $Y$ (finitely supported probability functions), mixed pointwise. Define recursively

$$D_T = \Delta(Z_T), \qquad D_t = \Delta(Z_t \times D_{t+1}) \quad (t = T-1, \dots, 1).$$

An element of $D_t$ is a *temporal lottery* from period $t$ on: it draws a current consumption $z \in Z_t$ jointly with a continuation lottery $d \in D_{t+1}$, which is resolved at period $t+1$. Each $D_t$ is a mixture set, and for $z \in Z_t$ and $d \in D_{t+1}$, $\delta_{(z,d)} \in D_t$ denotes the degenerate lottery on $(z, d)$. For a function $U_t$ on $Z_t \times D_{t+1}$ (or on $Z_T$ when $t = T$) and $p \in D_t$, write $E_p[U_t]$ for the finite sum of $U_t$ weighted by $p$.

**Definition (recursive expected utility representation).** A family of relations $\succsim_t$ on $D_t$, $t = 1, \dots, T$, has a *recursive expected utility representation* if there are functions $U_T\colon Z_T \to \mathbb{R}$ and, for $t \lt T$, $U_t\colon Z_t \times D_{t+1} \to \mathbb{R}$ and $u_t\colon Z_t \times I_{t+1} \to \mathbb{R}$, where $I_{t+1} = \{E_d[U_{t+1}] : d \in D_{t+1}\}$ and each $u_t(z, \cdot)$ is strictly increasing, such that for every $t$ and all $p, q \in D_t$

$$p \succsim_t q \iff E_p[U_t] \ge E_q[U_t], \qquad U_t(z, d) = u_t\big(z, E_d[U_{t+1}]\big) \quad (t \lt T).$$

**Setting (infinite horizon).** Let $C = [\underline{c}, \overline{c}]$ with $0 \lt \underline{c} \le \overline{c}$ be the set of consumption levels. For a compact metric space $Y$ let $\mathcal{M}(Y)$ be the space of Borel probability measures on $Y$ with the topology of weak convergence; it is again a compact metric space. A *space of infinite-horizon temporal lotteries* is a compact metric space $D$ together with a homeomorphism $\psi\colon D \to C \times \mathcal{M}(D)$. Through $\psi$, an element of $D$ is a pair $(c, m)$ of a deterministic current consumption $c \in C$ and a continuation lottery $m \in \mathcal{M}(D)$, which is resolved in the next period and selects the temporal lottery faced from then on.

## Depends on

- [Rational preference relation](../../preference-relations-and-choice/preference.md)

## Sources

- David M. Kreps and Evan L. Porteus, "Temporal Resolution of Uncertainty and Dynamic Choice Theory", *Econometrica* 46(1):185–200, 1978, [doi:10.2307/1913656](https://doi.org/10.2307/1913656), Sections 3–4 (temporal lotteries and the recursive representation).
- Larry G. Epstein and Stanley E. Zin, "Substitution, Risk Aversion, and the Temporal Behavior of Consumption and Asset Returns: A Theoretical Framework", *Econometrica* 57(4):937–969, 1989, [doi:10.2307/1913778](https://doi.org/10.2307/1913778), Section 2 and Appendix 1 (the space of infinite-horizon temporal lotteries) and Section 3 (recursive utility functions).
