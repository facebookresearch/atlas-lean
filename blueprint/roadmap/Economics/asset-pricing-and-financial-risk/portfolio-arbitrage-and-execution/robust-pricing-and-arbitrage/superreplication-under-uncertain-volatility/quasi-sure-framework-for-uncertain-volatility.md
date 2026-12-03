# Quasi-sure framework for uncertain volatility

Let $\Omega = C([0, T], \mathbb R)$ be the continuous paths $B = (B_t)$ with $B_0 = 0$, with the uniform norm, its Borel σ-field and canonical filtration $(\mathcal F_t)$. A probability measure on $\Omega$ is a *martingale measure* if the coordinate process $B$ is an $(\mathcal F_t)$-martingale under it; their set is $\mathcal P_m$, and $\langle B\rangle^P$ is the quadratic variation of $B$ under $P$.

- Fix a nonzero measure $\mu$ on $[0, T]$ with continuous distribution function $\mu_t = \mu([0, t])$. A set $\mathcal P \subseteq \mathcal P_m$ satisfies *hypothesis $H(\mu)$* if $\mu - \langle B\rangle^P$ is increasing $P$-almost surely for every $P \in \mathcal P$, written $d\langle B\rangle^P_t \le d\mu_t$. For a second nonzero measure $\underline\mu$, it satisfies *$H(\underline\mu, \mu)$* if $d\underline\mu_t \le d\langle B\rangle^P_t \le d\mu_t$ for every $P \in \mathcal P$.
- The *capacity* of $f \in C_b(\Omega)$ is $c(f) = \sup_{P \in \mathcal P} \|f\|_{L^2(\Omega, P)}$, extended to all functions on $\Omega$ through lower semicontinuous majorants, with $c(A) = c(1_A)$. A set is *polar* if $c(A) = 0$, and a property holds *quasi surely* (q.s.) if it holds outside a polar set.
- $\mathbb L$ is the completion of $C_b(\Omega)$ for the seminorm $c$, modulo q.s. equality.
- For elementary processes $h = \sum_i k_{t_i} 1_{]t_i, t_{i+1}]}$ with deterministic times and $k_{t_i}$ bounded, continuous and $\mathcal F_{t_i}$-measurable, $\|h\|_{\mathcal H} = c\big((\int_0^T h_s^2\,d\mu_s)^{1/2}\big)$, and $\mathcal H$ is the completion for this seminorm, modulo processes of seminorm $0$.
- $\mathcal K = \{I_T(h) : h \in \mathcal H\}$, where $I_T$ is the [quasi-sure stochastic integral](quasi-sure-stochastic-integral.md).
- The *superreplication price* of $f \in \mathbb L$ is

    $$\Lambda(f) = \inf\{a \in \mathbb R : a + g \ge f \text{ q.s. for some } g \in \mathcal K\}.$$

## Sources

- L. Denis and C. Martini, "A theoretical framework for the pricing of contingent claims in the presence of model uncertainty", *The Annals of Applied Probability* 16(2):827–852, 2006, <https://doi.org/10.1214/105051606000000169>, read from the Institute of Mathematical Statistics electronic reprint arXiv:math/0607111v1, which differs from the original only in pagination and typographic detail: Section 2.1, hypotheses $H(\mu)$ and $H(\underline\mu, \mu)$, the definition of the capacity (2.1.1) and of $\mathbb L$ (2.1.2); Section 2.2.1, the definition of $\mathcal H$; Section 2.2.2, $\mathcal K$; Section 2.3, the definition of $\Lambda$; Appendix, the extension of $c$.
