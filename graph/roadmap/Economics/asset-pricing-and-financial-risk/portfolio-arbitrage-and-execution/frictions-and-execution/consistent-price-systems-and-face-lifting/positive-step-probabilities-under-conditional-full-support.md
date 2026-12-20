# Positive step probabilities under conditional full support

Let $(S_t)_{t \in [0, T]}$ be a continuous adapted $(0, \infty)$-valued process with [conditional full support](conditional-full-support.md), let $\varepsilon \in (0, 1)$, and define stopping times and steps by $\tau_0 = 0$,

$$\tau_{n+1} = \inf\{t \ge \tau_n : S_t / S_{\tau_n} \notin ((1 + \varepsilon)^{-1}, 1 + \varepsilon)\} \wedge T, \qquad R_n = \begin{cases} \operatorname{sign}(S_{\tau_n} - S_{\tau_{n-1}}) & \text{if } \tau_n < T,\\ 0 & \text{if } \tau_n = T. \end{cases}$$

Then for every $n \ge 0$ and $z \in \{-1, 0, 1\}$, $P(R_{n+1} = z \mid \mathcal F_{\tau_n}) > 0$ almost surely on $\{\tau_n < T\}$.

## Depends on

- [Conditional full support and consistent price systems](conditional-full-support.md)
- [Filtrations and stopping times](../../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [Conditional full support holds at stopping times](conditional-full-support-at-stopping-times.md)
- [Strong conditional full support](strong-conditional-full-support.md)

## Proof

Fix $n$, write $\tau = \tau_n$ and $D = \{\tau < T\}$. By the linked lemma, $S$ has strong conditional full support. On $D$ let

$$f(s) = S_\tau \Bigl(1 + \frac{2 \varepsilon s}{T - \tau}\Bigr)^{z}, \quad s \in [0, T - \tau], \qquad \eta = \frac{\varepsilon S_\tau}{8};$$

both are $\mathcal F_\tau$-measurable, and $f(0) = S_\tau$. Strong conditional full support gives, almost surely on $D$,

$$P\Bigl(\sup_{s \in [0, T - \tau]} |S_{\tau + s} - f(s)| < \eta \Bigm| \mathcal F_\tau\Bigr) = \mu_\tau(B_{f, \eta}, \cdot) > 0,$$

where the conditional probability of an event built from the path and $\mathcal F_\tau$-measurable parameters is computed with the regular conditional distribution $\mu_\tau$. It remains to show that each path in this tube gives $R_{n+1} = z$. Put $a = 1 + \varepsilon$.

- $z = 0$. Then $f \equiv S_\tau$ and $S_{\tau + s} / S_\tau \in (1 - \varepsilon/8, 1 + \varepsilon/8)$ for $s \in [0, T - \tau]$. Since $(1 - \varepsilon/8) a > 1$ and $1 + \varepsilon/8 < a$, the ratio never leaves $(a^{-1}, a)$, so $\tau_{n+1} = T$ and $R_{n+1} = 0$.
- $z = 1$. Then

    $$S_{\tau + s} > f(s) - \eta \ge S_\tau (1 - \varepsilon/8) > S_\tau / a$$

    for all $s$, so the lower barrier is never reached, while $S_T > S_\tau (1 + 2\varepsilon - \varepsilon/8) > S_\tau a$. By continuity the path reaches $S_\tau a$ before time $T$, so $\tau_{n+1} < T$, $S_{\tau_{n+1}} = S_\tau a$ and $R_{n+1} = 1$.

- $z = -1$. Then $S_{\tau + s} < f(s) + \eta \le S_\tau (1 + \varepsilon/8) < S_\tau a$ for all $s$, so the upper barrier is never reached, while

    $$S_T < S_\tau \Bigl(\frac{1}{1 + 2\varepsilon} + \frac{\varepsilon}{8}\Bigr) \le \frac{S_\tau}{1 + \varepsilon},$$

    because

    $$\frac{1}{1 + \varepsilon} - \frac{1}{1 + 2\varepsilon} = \frac{\varepsilon}{(1 + \varepsilon)(1 + 2\varepsilon)} > \frac{\varepsilon}{6} > \frac{\varepsilon}{8}$$

    for $\varepsilon < 1$. By continuity the path reaches $S_\tau / a$ before time $T$, so $R_{n+1} = -1$.

The tube radius $\varepsilon S_\tau / 8$ is chosen so that each case above holds for every $\varepsilon \in (0, 1)$.

## Expansion

A proof needs the evaluation of the conditional probability of an event depending on the future path and on $\mathcal F_\tau$-measurable parameters through the regular conditional distribution, which has no separate page yet. A good expansion links a page for conditional expectations of jointly measurable functions of an $\mathcal F_\tau$-measurable parameter and the path under a regular conditional distribution.

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Lemma A.1 and its proof, with the stopping times (12) and steps (13) of Section 2.2.
