# Worst-case relative exposure of missed-dose protocols

Over all deterministic adherence sequences in the nonadherent bolus dosing model, the worst-case relative exposure $\lambda = \sup_\xi Z$ is bounded explicitly for the boost, single, double, fractional, $1.5$-dose, and triple-dose protocols, and is infinite for the all-dose protocol.

**Setting.** Work in the [nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md) with $\alpha \in (0, 1)$ and $b \ge 0$ for the boost protocol. Recall that

$$
\lambda = \sup_\xi Z = (1 - \alpha) \sup_\xi \sum_{n=0}^\infty \alpha^n f(X_{-n}),
$$

where the supremum ranges over all deterministic adherence sequences $\xi \in \{0, 1\}^{\mathbb{Z}}$.

**Theorem.**

1. *Boost protocol ($b \ge 0$).*

    $$
    \lambda^{\mathrm{boost}} = \max\!\left\{1,\ \frac{1 + b}{1 + \alpha}\right\}.
    $$

    In particular, specializing $b = 0, 1, \alpha, 1/2$ gives

    $$
    \lambda^{\mathrm{single}} = 1, \qquad \lambda^{\mathrm{double}} = \frac{2}{1 + \alpha}, \qquad \lambda^{\mathrm{frac}} = 1, \qquad \lambda^{1.5} = \max\!\left\{1,\ \frac{3}{2(1 + \alpha)}\right\}.
    $$

2. *Triple-dose protocol.*

    $$
    \lambda^{\mathrm{triple}} = \frac{3}{1 + \alpha + \alpha^2}.
    $$

3. *All-dose protocol.* $\lambda^{\mathrm{all}} = \infty$.

## Depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Proof depends on

- [Nonadherent bolus dosing model and relative exposure](nonadherent-bolus-dosing-model-and-relative-exposure.md)

## Proof sketch

For the boost protocol, the constant sequence $\xi \equiv 1$ gives $Z = 1$, and the alternating sequence $\xi_{2n} = 1, \xi_{2n+1} = 0$ gives $A = (1 + b)/(1 - \alpha^2)$ and hence $Z = (1 + b)/(1 + \alpha)$. Conversely, setting $M = \max\{1/(1 - \alpha),\ (1 + b)/(1 - \alpha^2)\}$, any concentration at most $M$ remains at most $M$ after a single dose ($\alpha M + 1 \le M$) and after $j \ge 1$ consecutive misses followed by a boost dose ($\alpha^{j+1} M + 1 + b \le \alpha^2 M + 1 + b \le M$), yielding the matching upper bound. For the triple-dose protocol, taking every third dose ($\xi_{3n} = 1$, other entries $0$) attains $A = 3/(1 - \alpha^3)$ and $Z = 3/(1 + \alpha + \alpha^2)$, while $M_3 = 3/(1 - \alpha^3)$ is invariant under every valid transition ($1$, $01$, $001$, or extra misses since $\alpha M_3 + 1 < M_3$ and $\alpha^2 M_3 + 2 < M_3$ for $\alpha \in (0, 1)$). For the all-dose protocol, missing $k$ consecutive doses before taking a dose gives $A \ge k + 1$ for arbitrarily large $k \ge 1$, so $\lambda^{\mathrm{all}} = \infty$.

## Sources

- Elijah D. Counterman and Sean D. Lawley, "What should patients do if they miss a dose of medication? A theoretical approach", *Journal of Pharmacokinetics and Pharmacodynamics* 48 (2021), 873–892, <https://doi.org/10.1007/s10928-021-09777-6> (Section 2.1.5 Theorem 1, Appendix Section A.4 Theorem 3); theorem and proof locators verified in the authors' manuscript arXiv:2102.05442 (2021), Section 2.1.5 (Theorem 1, Eq. (23)) and Appendix Section A.4 (Theorem 7 and Proof of Theorem 7, Eq. (72)), <https://doi.org/10.48550/arXiv.2102.05442>.
