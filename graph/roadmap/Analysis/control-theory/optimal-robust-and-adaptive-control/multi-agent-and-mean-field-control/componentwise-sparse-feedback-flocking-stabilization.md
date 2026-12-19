# Componentwise sparse feedback stabilization of the controlled Cucker–Smale system

For the controlled Cucker–Smale system with budget $M$, Caponigro–Fornasier–Piccoli–Trélat show that the feedback sets $U(x, v)$ drive every Filippov solution to consensus, with $\frac{d}{dt}V \le -\frac{2M}{N}\sqrt{V}$ before the consensus region, and that sampled solutions of the componentwise sparse feedback reach the consensus region in finite time.

Let $N \ge 2$, $d \ge 1$, $M > 0$, and let $a \in C^1([0, +\infty))$ be positive and nonincreasing with $a \in L^1(0, +\infty)$ (the standing assumption of Section 2). Use the controlled system (9), the constraint (8), $B$, $v_{\perp i}$, $\gamma$ from (12), the feedback sets $U(x, v)$ of Definition 4, the region $C_1$ and the feedback $u^\circ$ of Definition 5, all as on the page [Controlled Cucker–Smale system with sparse $\ell^1$ control budget](controlled-cucker-smale-system-with-sparse-budget.md). Along a trajectory write $X(t) = B(x(t), x(t))$ and $V(t) = B(v(t), v(t)) = \frac{1}{N} \sum_i \|v_{\perp i}(t)\|^2$, and $X_0 = X(0)$, $V_0 = V(0)$. The **consensus region** (Definition 3) is the set of $(x, v)$ with

$$
\int_{\sqrt{B(x, x)}}^\infty a\bigl(\sqrt{2N}\, r\bigr)\, dr \ge \sqrt{B(v, v)}, \tag{7}
$$

and a solution tends to **consensus** if $\lim_{t \to \infty} \|v_i(t) - \bar{v}\| = 0$ for every $i$. The **sampling solution** with sampling time $\tau > 0$ (Definition 6) of $\dot{z} = f(z, u^\circ(z))$, $z = (x, v)$, $f$ the right-hand side of (9), is the continuous function that solves $\dot{z}(t) = f(z(t), u^\circ(z(k\tau)))$ on each $[k\tau, (k+1)\tau]$, $k \ge 0$, starting from the endpoint of the previous interval.

**Theorem (Caponigro–Fornasier–Piccoli–Trélat, Theorems 1–3).**

1. (**Filippov solutions; Theorem 1 and (15)–(17).**) Set $F(x, v) = \{(v, -L_x v + u) : u \in U(x, v)\}$. For every $(x_0, v_0)$, the differential inclusion $(\dot{x}, \dot{v}) \in F(x, v)$, $(x(0), v(0)) = (x_0, v_0)$, is well-posed (its solutions exist for all $t \ge 0$) and its solutions converge to consensus. Along such a solution let $T$ be the smallest time with $V(T) = \gamma(X(T))^2$ ($T = +\infty$ if there is none). Then for almost every $t \in (0, T)$,

    $$
    \frac{d}{dt} V(t) \le -\frac{2M}{N} \sqrt{V(t)}, \tag{15}
    $$

    and the time needed to reach the consensus region is at most $T_0 = \frac{N}{M}\bigl(\sqrt{V_0} - \gamma(\bar{X})\bigr)$, where $\bar{X} = 2X_0 + \frac{N^4}{2M^2} V_0^2$.
2. (**Sampled solutions approach Filippov solutions; Theorem 2.**) For every $\tau > 0$ let $(x_\tau, v_\tau)$ be the sampling solution of (9) associated with $u^\circ$ and initial data $(x_0, v_0)$. Every closure point of the family $((x_\tau, v_\tau))_{\tau > 0}$ is a Filippov solution of the inclusion in part 1.
3. (**Sampled solutions reach the consensus region; Theorem 3 and Remark 5.**) For every $(x_0, v_0)$ there is $\tau_0 > 0$, depending on $N$, $M$, $(x_0, v_0)$ and $a$, such that for every $\tau \in (0, \tau_0]$ the sampling solution of (9) associated with $u^\circ$, sampling time $\tau$ and initial data $(x_0, v_0)$ reaches the consensus region within time

    $$
    T_0' = \frac{2N}{M}\Bigl(\sqrt{V_0} - \gamma(\bar{X}')\Bigr), \qquad \bar{X}' = 2B(x_0, x_0) + \frac{2N^4}{M^2} B(v_0, v_0)^2,
    $$

    and the sampled control is switched off as soon as the sampled trajectory enters $C_1$.

## Remarks

The source's claims beyond the statement above. Remark 4 (Section 2.2): "Notice that $C_1$ is strictly contained in the consensus region and, moreover, every trajectory of the uncontrolled system (2) originating in $C_1$ remains in $C_1$ (see Lemma 5 in the Appendix). Hence when the system enters the region $C_1$, in which there is no longer need to control, the control switches-off automatically end it is set to 0 forever."

## Depends on

- [Controlled Cucker–Smale system with sparse $\ell^1$ control budget](controlled-cucker-smale-system-with-sparse-budget.md): the system, the feedback sets $U(x, v)$, $C_1$ and $u^\circ$.

## Proof depends on

- [Controlled Cucker–Smale system with sparse $\ell^1$ control budget](controlled-cucker-smale-system-with-sparse-budget.md): the structure of $U(x, v)$ (Remark 3).
- [Unconditional and conditional Cucker–Smale flocking](../../../../Dynamics/smooth-dynamics/synchronization-and-collective-motion/cucker-smale-unconditional-and-conditional-flocking.md): a sufficient condition for consensus of the uncontrolled system, the role of Proposition 1 in the proof.

## Sources

- [M. Caponigro, M. Fornasier, B. Piccoli, and E. Trélat, Sparse stabilization and control of alignment models, *Math. Models Methods Appl. Sci.* 25 (2015), 521–564](https://doi.org/10.1142/S0218202515400059), Section 1.2, Definitions 2–3 and (7); Section 2.2, Theorem 1 with (15)–(17), Remark 4, Definition 6 and Theorem 2; Section 2.3, Theorem 3 and Remark 5.
