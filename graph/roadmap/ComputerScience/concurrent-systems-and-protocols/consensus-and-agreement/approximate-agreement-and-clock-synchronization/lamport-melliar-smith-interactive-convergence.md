# Lamport–Melliar-Smith fault-tolerant clock synchronization algorithms

Three resynchronization algorithms keep the clocks of nonfaulty processes synchronized despite arbitrary process and clock faults, including two-faced clocks: interactive convergence and an oral-messages algorithm need fewer than a third faulty, and a signed-messages algorithm works with fewer than half faulty, under the source's timing hypotheses.

**Theorem (Lamport and Melliar-Smith, 1985).** Consider $n$ processes, each with a physical clock, of which at most $m$ are faulty; faulty processes and their clocks may behave arbitrarily, including "two-faced" clocks that present different values to different processes. The clock of a nonfaulty process is *good* (assumption A1): monotonic and differentiable with rate within $\rho/2$ of one second per second, for a constant $\rho \ge 0$. Clocks are resynchronized every $R$ seconds: $T^{(i)} = T^{(0)} + iR$, $R^{(i)} = [T^{(i)}, T^{(i+1)}]$, and process $p$ uses on $R^{(i)}$ the logical clock $c^{(i)}_p(T) = c_p(T + C^{(i)}_p)$ with $C^{(0)}_p = 0$; all reading of clocks for a resynchronization takes place in $S^{(i)} = [T^{(i+1)} - S, T^{(i+1)}]$. The assumptions are (A0) $|c_p(T^{(0)}) - c_q(T^{(0)})| < \delta_0$ for all $p, q$, and (A2) if the Clock Synchronization Condition holds for $i$ and $p$ is nonfaulty up to time $T^{(i+1)}$, then for each other process $q$, $p$ obtains during $S^{(i)}$ a value $\Delta_{qp}$, and if $q$ is also nonfaulty up to $T^{(i+1)}$, then $|c^{(i)}_p(T_0 + \Delta_{qp}) - c^{(i)}_q(T_0)| < \epsilon$ for some $T_0 \in S^{(i)}$ ($\Delta_{pp} = 0$). The *Clock Synchronization Condition* for $i$ (with parameters $\delta, \Sigma$) requires, whenever all but at most $m$ processes are nonfaulty up to $T^{(i+1)}$: (S1) $|c^{(i)}_p(T) - c^{(i)}_q(T)| < \delta$ for all $T \in R^{(i)}$ and all $p, q$ nonfaulty up to $T^{(i+1)}$; (S2) $|C^{(i+1)}_p - C^{(i)}_p| < \Sigma$ for every $p$ nonfaulty up to $T^{(i+1)}$.

The source states its theorems under its standing approximation convention (its Section 3.4): it assumes $n\rho \ll 1$ and $R \gg \epsilon$, neglects quantities of order $n\rho\epsilon$ and $n\rho^2$, writes $x \approx y$ for equality up to such terms, $x \lesssim y$ for $x < y'$ with $y' \approx y$, and $x \ll y$ for $x$ negligible relative to $y$. With this convention, the following are the source's theorems.

1. (CNV, Theorem 1.) Let $n' = n/(n - 3m)$ and $S' = (n - m)S/n$. If $3m < n$, $\delta \gtrsim \max\bigl(n'(2\epsilon + \rho(R + 2S')),\ \delta_0 + \rho R\bigr)$ and $\delta \ll \min(R, \epsilon/\rho)$ (read as $\delta \ll R$ when $\rho = 0$), then Algorithm CNV, in which $C^{(i+1)}_p = C^{(i)}_p + \Delta_p$ with $\Delta_p = \frac1n\sum_{r=1}^n \bar\Delta_{rp}$, where $\bar\Delta_{rp} = \Delta_{rp}$ if $r \ne p$ and $|\Delta_{rp}| < \Delta$ and $\bar\Delta_{rp} = 0$ otherwise, and $\Delta \approx \delta + \epsilon$, satisfies the Clock Synchronization Condition for all $i$ with $\Sigma = \Delta$.
2. (Median rule, Theorem 2.) Condition CC with accuracy $\Omega \ll R$ requires, for all $i$: if the Clock Synchronization Condition holds for $i$, then for all $p, q$ nonfaulty up to $T^{(i+2)}$, the values $\bar\Delta_{rp}$ obtained by $p$ (each a real number or NULL, with $\bar\Delta_{pp} = 0$) satisfy, for every $r \ne p, q$, either $|\bar\Delta_{rp} - [\Delta_{qp} + \bar\Delta_{rq}]| < \Omega$ or $\bar\Delta_{rp} = \bar\Delta_{rq} = \mathrm{NULL}$, and $\bar\Delta_{qp} \ne \mathrm{NULL}$ with $|\bar\Delta_{qp} - \Delta_{qp}| < \Omega$. If $2m < n$, $\delta_0 < \Omega + \epsilon + \rho S$ and CC holds for all $i$, then setting $c^{(i+1)}_p(T) = c^{(i)}_p(T + \Delta_p)$ with $\Delta_p$ the central order statistic $a_{\lceil s/2 \rceil}$ of the nonempty multiset $a_1 \le \dots \le a_s$ of non-NULL reports $\bar\Delta_{rp}$ (nonempty because $\bar\Delta_{pp} = 0$) satisfies the Clock Synchronization Condition for all $i$ with

$$
\delta \approx \Omega + \epsilon + \rho(R + S), \qquad \Sigma \approx 2(\Omega + \epsilon) + \rho(R + S).
$$

The source prints the hypothesis as $m \le \lfloor n/2 \rfloor$ and the median of $n$ values as $a_{\lfloor n/2 \rfloor}$. Read literally (one-indexed), that rule can select a faulty outlier: for $n = 3$ and $m = 1$, if the two correct clocks agree and the faulty process reports the same value $-K$ to both, the sorted reports are $(-K, 0, 0)$ and $a_1 = -K$, violating any fixed bound S2 for large $K$; and with half of the processes faulty no central rank need lie between correct values. The source's Lemma 7 uses a strict majority of close observations, so the statement above uses $2m < n$ and the central order statistic, under which more than half of the $s$ reports come from nonfaulty processes and the chosen value lies between two of them; the estimates for $\delta$ and $\Sigma$ are the source's.
3. (COM, Theorem 3.) If all but at most $m$ processes are nonfaulty up to $T^{(i+1)}$ and $n > 3m$, the oral messages algorithm applied to clock differences satisfies CC with $\Omega = (2m + 1)(3\epsilon + 2\rho S)$; with item 2 this gives $\delta \approx (6m + 4)\epsilon + (4m + 3)\rho S + \rho R$ and $\Sigma \approx (12m + 8)\epsilon + (8m + 5)\rho S + \rho R$.
4. (CSM, Theorem 4.) Assume $2m < n$ (a strict majority of nonfaulty processes, needed for item 2). Under assumption A2′ (a message caused by an event at real time $t_0$ arrives at a time $t_1$ with $|t_1 - t_0 - \gamma| < \epsilon$ if both processes are nonfaulty, and $t_1 - t_0 \gtrsim \gamma - \epsilon$ always, for a constant $\gamma$ with $n\rho\gamma \ll \epsilon$) and with unforgeable signatures, if all but at most $m$ processes are nonfaulty up to $T^{(i+1)}$, the signed messages algorithm CSM($m$) satisfies CC with $\Omega \approx (m + 5)\epsilon + 2\rho S$; with item 2 this gives $\delta \approx (m + 6)\epsilon + 3\rho S + \rho R$ and $\Sigma \approx (2m + 12)\epsilon + 5\rho S + \rho R$.

The source cites the necessity of $n > 3m$ without signatures and concludes that CNV and COM use the minimal number of processes.

## Expansion

For CNV, the Clock Synchronization Condition for interval $i$ implies that the observed difference between two nonfaulty clocks is less than $\delta + \epsilon$ (Lemma 1), so values outside this window can be discarded, while the at most $m$ faulty values inside it can make the averages computed by two nonfaulty processes differ only by an amount proportional to $m/n$ times the window; an induction over intervals then shows that the drift accumulated in $R$ seconds is pulled back below $\delta$ when the hypotheses of Theorem 1 hold. For COM and CSM, Theorem 2 shows that clock values satisfying interactive consistency allow every nonfaulty process to compute, by the median, an adjustment that keeps them within $\delta$; COM obtains such values by the oral messages algorithm (Theorem 3), and CSM by the signed messages algorithm with signed clock readings (Theorem 4). Because the source's theorems are stated up to neglected terms of order $n\rho\epsilon$ and $n\rho^2$, a formalization must make this convention precise, for example by carrying explicit error terms of these orders through Lemmas 1–5 and the median lemmas.

Key unstated prerequisites needed before this node is ready for formalization:

- Good clocks: monotone differentiable clocks with bounded rate error, and clock-reading error.
- The Clock Synchronization Condition S1–S2 over resynchronization intervals, with endpoints included.
- The interactive consistency conditions CC and their accuracy parameter.
- The oral messages and signed messages algorithms applied to clock values.

## Depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Interactive consistency](../../byzantine-agreement/byzantine-agreement-bounds/interactive-consistency.md)

## Proof depends on

- [Fail-stop, omission and Byzantine faults](../../distributed-execution-models/fail-stop-omission-and-byzantine-faults.md)
- [Interactive consistency](../../byzantine-agreement/byzantine-agreement-bounds/interactive-consistency.md)
- [The oral messages algorithm](../../byzantine-generals-problem/om.md)
- [Byzantine agreement with signed messages](../../byzantine-generals-problem/byzantine-agreement-with-signed-messages.md)
- [Timed message-passing runs](../../distributed-execution-models/timed-message-passing-runs.md)

## Sources

- Leslie Lamport and P. M. Melliar-Smith, "Synchronizing clocks in the presence of faults", *Journal of the ACM* 32(1), 1985, 52–78, [https://doi.org/10.1145/2455.2457](https://doi.org/10.1145/2455.2457) (Section 1 and Section 2 for the assumptions and algorithms; Definition 1 and Section 3 for good clocks and the Clock Synchronization Condition; Section 3.4 for the approximation convention; Theorem 1 in Section 4 for CNV; Theorems 2 and 3 in Section 5 for the median rule and COM; Assumption A2′ and Theorem 4 in Section 5.2 for CSM; read in this published version; author copy at [lamport.azurewebsites.net](https://lamport.azurewebsites.net/pubs/clocks.pdf)).
