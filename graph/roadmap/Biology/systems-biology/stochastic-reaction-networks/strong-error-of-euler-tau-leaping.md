# Strong error of Euler tau-leaping under the classical scaling

Under the classical scaling of a mass-action reaction network, Euler tau-leaping with step $h_V = V^{-\beta}$, coupled to the exact process through common Poisson processes, has expected error $O(h_V)$, uniformly in time on an interval $[0, T]$ whose length is a whole multiple of the step.

Let $X^V$ and $Z^V$ be the normalized exact process and the normalized Euler tau-leap process of [Euler tau-leaping under the classical scaling](euler-tau-leaping-under-classical-scaling.md), for a fixed network, constants $d_k > 0$, initial point $x_0$, horizon $T > 0$, cutoff $\gamma$ and exponent $\beta \in (0, 1)$, so that $h_V = V^{-\beta}$.

**Theorem (Anderson, Ganguly and Kurtz).** There is a constant $C = C(T) > 0$, which depends on $T$ and the fixed data but not on $V$ or on the common initial point $X^V(0)$, such that for every $V \ge 1$ for which $T$ is a whole multiple of $h_V$, that is, for which the step grid $0 = t_0 < t_1 < \cdots < t_N = T$ with $t_n - t_{n-1} = h_V$ ends at $T$,

$$
\sup_{t \le T}\, E\,\bigl|X^V(t) - Z^V(t)\bigr| \le C\, V^{-\beta} = C\, h_V ,
$$

where $|\cdot|$ is the Euclidean norm.

## Remarks

The source's claims beyond the statement above.

- Let $W^V$ be the midpoint tau-leap process of (3.3): it solves the equation of $Z^V$ with $A^V_k(Z^V(\eta(s)))$ replaced by $A^V_k(\rho^V(W^V(\eta(s))))$, where $\rho^V(z) = z + \tfrac12 V^{-\beta} \sum_k A^V_k(z) \nu_k$, and it is driven by the same $Y_k$ and started at $X^V(0)$ (p. 10). Then, for every $V \ge 1$ for which the same step grid ends at $T$, as in §3, $\sup_{t \le T} E|X^V(t) - W^V(t)| \le C V^{-\kappa(\beta)}$ for a constant $C = C(T)$, with $\kappa(\beta) = \min\bigl((1 + \beta)/2,\, 2\beta\bigr)$ (Theorem 3.3, p. 12).

## Depends on

- [Euler tau-leaping for a reaction network under the classical scaling](euler-tau-leaping-under-classical-scaling.md)

## Proof depends on

- [The scaled truncated mass-action intensities have bounded derivatives uniformly in the system size](scaled-intensities-have-uniformly-bounded-derivatives.md), for the bound and the Lipschitz constant of the intensities.
- [Coupled Poisson time changes with a frozen Euler clock have the expected absolute difference of their clocks](coupled-time-changes-for-euler-tau-leaping/coupled-poisson-time-changes-with-a-frozen-euler-clock.md), applied to the unnormalized processes $V X^V$ and $V Z^V$.
- [Gronwall inequality in integral form](../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/gronwall-inequality/gronwall-inequality-integral-form.md)
- [Tonelli's theorem for iterated integrals](../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md), for exchanging the expectation and the time integral.
- [Norm of an integral](../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/norm-integral-le-integral-norm.md)

## Sources

- D. F. Anderson, A. Ganguly and T. G. Kurtz, "Error analysis of tau-leap simulation methods", *Ann. Appl. Probab.* 21 (2011), 2226–2262, <https://doi.org/10.1214/10-aap756>; read in the Institute of Mathematical Statistics' electronic reprint of the article, posted as arXiv:0909.4790v3, <https://arxiv.org/abs/0909.4790v3>, with the reprint's page numbers: §3.2, Theorem 3.2 and its proof, pp. 11–12, and (3.3), p. 10, with Theorem 3.3, p. 12. The step grid ending at $T$, so that $T$ is a whole multiple of $h_V$, is the standing assumption of the source's §3 (p. 10), under which both theorems are stated here.
