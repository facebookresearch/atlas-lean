# Below the barrier, the barrier value factors at the barrier

In [de Finetti's dividend problem](../de-finetti-s-dividend-problem.md) for a spectrally negative Lévy process $X$ with discount rate $q > 0$, let $a > 0$, $\tau_a^+ = \inf\{t > 0 : X_t > a\}$ and $\tau_0^- = \inf\{t > 0 : X_t < 0\}$. For every $x \in [0, a)$,

$$v_a(x) = E_x\bigl[e^{-q\tau_a^+} \mathbf 1_{\{\tau_a^+ < \tau_0^-\}}\bigr]\, v_a(a).$$

## Depends on

- [De Finetti's dividend problem](../de-finetti-s-dividend-problem.md): the barrier strategy and its value $v_a$.

## Proof depends on

- [Spectrally negative Lévy processes have no upward jumps](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/spectrally-negative-levy-processes-have-no-upward-jumps.md): on $\{\tau_a^+ < \infty\}$, $X_{\tau_a^+} = a$. Indeed $\tau_a^+ > 0$ as $X_0 = x < a$ and paths are right-continuous; $X_{\tau_a^+} \ge a$ by right-continuity, since $X$ exceeds $a$ at times decreasing to $\tau_a^+$; and $X_{\tau_a^+} \le X_{\tau_a^+ -} \le a$, since $X \le a$ on $[0, \tau_a^+)$.
- [Lévy process](../../../../../Probability/infinite-divisibility-regular-variation/spectrally-negative-levy-processes/levy-process.md): the strong Markov property at the stopping time $\tau_a^+$. Write $L^a$, $U^a = X - L^a$ and $\sigma$ for the dividends, controlled surplus and ruin time of $\pi_a$. For $t \le \tau_a^+$, $\sup_{0 \le s < t} X_s \le a$, so $L^a_t = 0$ and $U^a_t = X_t$ there. On $\{\tau_0^- < \tau_a^+\}$ ruin is at $\sigma = \tau_0^-$ with $L^a = 0$ up to it, so it contributes $0$; on $\{\tau_0^- = \tau_a^+ = \infty\}$, $L^a \equiv 0$; the two times never coincide, as $X_{\tau_0^-} \le 0 < a$. On $\{\tau_a^+ < \tau_0^-\}$, let $\tilde X_u = X_{\tau_a^+ + u}$; since $X_{\tau_a^+} = a \ge \sup_{s < \tau_a^+} X_s$, for $u > 0$ we have $\sup_{0 \le s < \tau_a^+ + u} X_s = \sup_{0 \le r < u} \tilde X_r$, so $L^a_{\tau_a^+ + u}$ is the barrier-$a$ dividend process of $\tilde X$, the controlled surplus after $\tau_a^+$ is that of $\tilde X$, and $\sigma = \tau_a^+ + \tilde\sigma$ with $\tilde\sigma$ the ruin time of $\tilde X$ under $\pi_a$. Hence $\int_0^\sigma e^{-qt}\, dL^a_t$ $= e^{-q\tau_a^+} \int_0^{\tilde\sigma} e^{-qu}\, d\tilde L^a_u$, and conditioning on $\mathcal F_{\tau_a^+}$, the strong Markov property with $\tilde X_0 = a$ gives the factor $E_a\bigl[\int_0^{\sigma} e^{-qu}\, dL^a_u\bigr] = v_a(a)$.

## Sources

- F. Avram, Z. Palmowski and M. R. Pistorius, "On the optimal dividend problem for a spectrally negative Lévy process", *Annals of Applied Probability* 17(1):156–180, 2007, <https://doi.org/10.1214/105051606000000709>, proof of Proposition 1 (the strong Markov step, there written for the process reflected at its supremum and the hitting time of $0$).
