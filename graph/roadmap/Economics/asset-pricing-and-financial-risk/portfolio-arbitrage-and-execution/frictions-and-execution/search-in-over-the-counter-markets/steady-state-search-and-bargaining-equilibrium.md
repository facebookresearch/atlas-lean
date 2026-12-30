# Existence and uniqueness of the steady-state search-and-bargaining equilibrium when high-type investors outnumber the supply

Consider the [investor-type mass dynamics](investor-type-masses.md) with

$$\lambda > 0, \quad \rho > 0, \quad \lambda_u > 0, \quad \lambda_d > 0, \quad 0 < s < y, \qquad\text{where } y = \frac{\lambda_u}{\lambda_u + \lambda_d},$$

and let $r > 0$ be the discount rate, $\delta > 0$ the holding cost of a low-type owner, $q \in [0, 1]$ the bargaining power of a selling investor against a buying investor, $z \in [0, 1]$ that of a marketmaker against an investor, and $\tilde q \in [0, 1]$ a fixed constant. Call real numbers $\mu_{ho}, \mu_{hn}, \mu_{lo}, \mu_{ln}, V_{ho}, V_{hn}, V_{lo}, V_{ln}, P, A, B, M$ a *steady-state equilibrium* if

1. $(\mu_{ho}, \mu_{hn}, \mu_{lo}, \mu_{ln}) \in [0, 1]^4$ is a [steady state](steady-state-investor-type-masses.md) of the mass dynamics;
2. the values satisfy the stationary value equations

    $$\begin{aligned}
    (r + \lambda_u + 2\lambda\mu_{hn} + \rho)\, V_{lo} &= \lambda_u V_{ho} + 2\lambda\mu_{hn} P + \rho B + (2\lambda\mu_{hn} + \rho) V_{ln} + 1 - \delta,\\
    (r + \lambda_u)\, V_{ln} &= \lambda_u V_{hn},\\
    (r + \lambda_d)\, V_{ho} &= \lambda_d V_{lo} + 1,\\
    (r + \lambda_d + 2\lambda\mu_{lo} + \rho)\, V_{hn} &= \lambda_d V_{ln} + (2\lambda\mu_{lo} + \rho) V_{ho} - 2\lambda\mu_{lo} P - \rho A;
    \end{aligned}$$

3. with the reservation values $V_l = V_{lo} - V_{ln}$ and $V_h = V_{ho} - V_{hn}$, the prices are $P = (1 - q) V_l + q V_h$, $A = z V_h + (1 - z) M$ and $B = z V_l + (1 - z) M$, where the interdealer price $M$ is the reservation value of the long side of the market: $M = V_h$ if $\mu_{lo} < \mu_{hn}$, $M = V_l$ if $\mu_{lo} > \mu_{hn}$, and $M = \tilde q V_h + (1 - \tilde q) V_l$ if $\mu_{lo} = \mu_{hn}$;
4. $V_l \le V_h$.

Then there is exactly one steady-state equilibrium. In it, the masses are the steady state of the [steady-state mass page](steady-state-of-investor-type-masses.md), $\mu_{lo} < \mu_{hn}$, $M = V_h$, and, with $\psi_d = \lambda_d + 2\lambda\mu_{lo}(1 - q)$ and $\psi_u = \lambda_u + 2\lambda\mu_{hn} q + \rho(1 - z)$,

$$A = \frac1r - \frac{\delta}{r}\,\frac{\psi_d}{r + \psi_u + \psi_d}, \quad B = \frac1r - \frac{\delta}{r}\,\frac{z r + \psi_d}{r + \psi_u + \psi_d}, \quad P = \frac1r - \frac{\delta}{r}\,\frac{(1 - q) r + \psi_d}{r + \psi_u + \psi_d},$$

and $V_h - V_l = \delta/(r + \psi_u + \psi_d) > 0$.

## Remarks

The source's claims beyond the statement above. The source's definition of an equilibrium (Section 2, p. 1824) also asks the values to be the investors' value functions (9), solving the time-dependent equations (10), and Theorem 2 also asserts an equilibrium for every initial mass distribution and a unique steady-state equilibrium for the other parameter values, among them $s \ge y$ and the market without marketmakers, $\rho = 0$ (Section 1, p. 1820). These claims are on the [existence page for any initial mass distribution](search-and-bargaining-equilibria-from-any-initial-mass-distribution.md), not here. The four stationary value equations above are the source's equations (A.5) (Appendix, p. 1838), which the source obtains from (10) with zero time derivatives; this page takes (A.5) as printed, whose last equation has $\mu_{lo}$ in the meeting term where the last equation of (10) as printed has $\mu_{ho}$.

## Depends on

- [Steady-state investor-type masses](steady-state-investor-type-masses.md)
- [Steady state of the investor-type masses when high-type investors outnumber the asset supply](steady-state-of-investor-type-masses.md)

## Proof depends on

- [Steady state of the investor-type masses when high-type investors outnumber the asset supply](steady-state-of-investor-type-masses.md)
- [Steady-state reservation values and prices in the over-the-counter market](steady-state-reservation-values-and-prices.md)

## Proof

1. *The masses.* By the [steady-state mass page](steady-state-of-investor-type-masses.md), under the stated hypotheses the mass dynamics has exactly one steady state in $[0, 1]^4$, with $\mu_{hn} = y - s + \mu_{lo}$. Since $y > s$, $\mu_{lo} < \mu_{hn}$. So condition 1 fixes the masses, and in condition 3 the interdealer price is $M = V_h$.
2. *Reduction to the price page.* With these masses and $M = V_h$, conditions 2 and 3 say exactly that $V_{ho}, V_{hn}, V_{lo}, V_{ln}, P, A, B, M$ is a steady-state value and price system in the sense of the [price page](steady-state-reservation-values-and-prices.md), whose hypotheses ($0 < s < y$, $r > 0$, $\delta > 0$, $q, z \in [0, 1]$, the steady-state masses) hold.
3. *Existence.* By the converse part of the price page, its values of $V_l, V_h, P, A, B, M$ extend to a steady-state value and price system. Together with the masses of step 1 it satisfies conditions 1 to 3. Since $r > 0$ and $\psi_u, \psi_d \ge 0$, the price page gives $V_h - V_l = \delta/(r + \psi_u + \psi_d) > 0$, so condition 4 holds. The prices are those of the price page, which are the formulas above.
4. *Uniqueness.* Take any steady-state equilibrium. By step 1 its masses are the steady state and $M = V_h$; by step 2 and the price page, $V_l$ and $V_h$ are given by the price page's formulas, and then $P$, $A$, $B$ and $M = V_h$ are fixed by condition 3. It remains to fix the four values. The second equation of condition 2 gives $V_{hn} = (r + \lambda_u) V_{ln}/\lambda_u$, as $\lambda_u > 0$. Substituting $V_{ho} = V_h + V_{hn}$ and $V_{lo} = V_l + V_{ln}$ into the third equation gives

    $$\Bigl(\frac{(r + \lambda_d)(r + \lambda_u)}{\lambda_u} - \lambda_d\Bigr) V_{ln} = 1 + \lambda_d V_l - (r + \lambda_d) V_h,$$

    and the coefficient equals $r(r + \lambda_u + \lambda_d)/\lambda_u > 0$. So $V_{ln}$ is fixed, and then so are $V_{hn}$, $V_{lo} = V_l + V_{ln}$ and $V_{ho} = V_h + V_{hn}$. Hence any two steady-state equilibria coincide.

## Sources

- D. Duffie, N. Gârleanu and L. H. Pedersen, "Over-the-counter markets", *Econometrica* 73(6):1815–1847, 2005, <https://doi.org/10.1111/j.1468-0262.2005.00639.x>, authors' copy: <https://people.stern.nyu.edu/lpederse/papers/DGP_OTC.pdf>: Section 2, the equations (10), the prices (11)–(13), the interdealer price, Condition 1, the definition of an equilibrium and Theorem 2 (the unique steady-state equilibrium and the prices (14)–(16)), pp. 1823–1824; Appendix, the proof of Theorem 2, equations (A.5)–(A.7) and $\Delta V_l < \Delta V_h$, pp. 1838–1839. The determination of the four values $V_{ho}, V_{hn}, V_{lo}, V_{ln}$ in step 4 is derived here; the source's proof stops at the reservation values.
