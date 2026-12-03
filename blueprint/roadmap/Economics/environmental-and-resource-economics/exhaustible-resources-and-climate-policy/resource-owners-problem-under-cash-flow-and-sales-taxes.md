# Resource owner's problem under cash flow and sales taxes

In Sinn's supply-side model of climate policy, a competitive resource owner holds a stock $S(t)$ of carbon in situ, with $S(0) = S_0$, and extracts at rate $R(t) \ge 0$, so that $\dot S = -R$. Extraction costs $g(S)$ per unit, with $g$ differentiable and $g' < 0$, and the extracted carbon sells at the consumer price $P(t)$, which the owner takes as given. The owner discounts at the market interest rate $i$ plus a constant expropriation hazard $\pi \ge 0$, so that ownership survives to time $t$ with probability $e^{-\pi t}$.

Two taxes are levied. A *cash flow tax* leaves the owner the fraction $\theta^\ast(t) = \theta^\ast(0)\, e^{\hat\theta^\ast t}$ of the cash flow, with $\theta^\ast(0) > 0$ and $\hat\theta^\ast$ constant; a *sales tax* at rate $\tau$ on the consumer price leaves the owner the fraction $\theta = 1 - \tau \in (0, 1]$ of the price. The source's Appendix allows a time-varying sales tax factor $\theta(t)$, possibly depending on aggregate extraction through $\tau(R, t)$; this page specializes to a constant $\theta$, the case of the source's constant ad valorem tax (14). As in the source, the discount rate exceeds the growth rate of the cash flow tax factor, $i + \pi > \hat\theta^\ast > c$ for a constant $c < 0$, so that the discount rate $i + \pi - \hat\theta^\ast$ in the problem is positive. The owner's problem is

$$
\max_{R} \int_0^\infty \theta^\ast(0)\big(\theta P(u) R(u) - g(S(u))R(u)\big)\, e^{-(i + \pi - \hat\theta^\ast)u}\, du \quad \text{subject to } \dot S = -R,\ S(0) = S_0.
$$

With the current-value Hamiltonian $H = \theta^\ast(0)\big(\theta P R - g(S)R\big) - \lambda R$, the source's *stationarity system* for a path $(R, S, \lambda)$ consists of the stationarity condition and the canonical equation

$$
\lambda = \theta^\ast(0)\big(\theta P - g(S)\big), \qquad \dot\lambda = (i + \pi - \hat\theta^\ast)\lambda + \theta^\ast(0)\, g'(S)\, R,
$$

which the source lists as necessary conditions for an optimum, together with the transversality condition

$$
\lim_{t \to \infty} \theta^\ast(0) S(t)\lambda(t) e^{-(i + \pi - \hat\theta^\ast)t} = 0.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- H.-W. Sinn, "Public policies against global warming: a supply side approach", *International Tax and Public Finance* 15(4):360–394, 2008, <https://doi.org/10.1007/s10797-008-9082-z>; published version (open access at the publisher): Section 3.1 (extraction costs $g(S)R$ with $g' < 0$), Section 3.3 (expropriation hazard $\pi$), Section 5 (cash flow tax (13), ad valorem tax, changing cash flow tax (15)) and the Appendix (problem (A.1), Hamiltonian (A.2), conditions (A.3)–(A.5)).
