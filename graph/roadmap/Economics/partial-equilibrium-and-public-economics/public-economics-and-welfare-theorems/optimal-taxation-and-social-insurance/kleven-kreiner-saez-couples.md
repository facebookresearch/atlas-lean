# Kleven-Kreiner-Saez negative jointness in couple taxation

In the optimal taxation of couples whose primary earner chooses earnings and whose secondary earner chooses whether to work, the extra tax due when the secondary earner works falls as primary earnings rise.

**Setting.** A couple has primary ability $n$ with density $f>0$ on $[\underline n,\bar n]$, $0<\underline n<\bar n<\infty$, and a secondary participation cost $q\ge0$ drawn independently of $n$ from a continuous distribution $P$. The primary earner chooses earnings $z$ at disutility $h(z/n)$, with $h$ smooth, increasing and strictly convex; the secondary earner earns a fixed $w>0$ if working. The tax is $T_0(z)$ if the secondary earner stays home and $T_1(z)$ if working, and couple utility is $u(c)-h(z/n)-q\cdot\mathbf 1[\text{work}]$ with $u$ strictly increasing and strictly concave. The planner maximizes the expectation of a strictly increasing, concave transform of couple utility subject to a revenue requirement. The participation tax is $\tau(z)=T_1(z)-T_0(z)$.

**Theorem (Kleven, Kreiner and Saez 2009).** Use the quasilinear work-cost model of Kleven, Kreiner and Saez (2009), Section 2, including Assumptions 1–4 of Proposition 3 and their no-bunching condition. At the optimum the marginal rate on the primary earner conditional on the secondary earner working is weakly below the rate for the same primary ability conditional on the secondary earner not working. The participation tax, indexed by primary ability under the optimal allocation, is weakly nonincreasing:

$$
\frac{d\tau(n)}{dn}\le0\quad\text{where the derivative exists},\qquad \tau(n)=w-\big[(z_1(n)+w-T_1(z_1(n))-h(z_1(n)/n))-(z_0(n)-T_0(z_0(n))-h(z_0(n)/n))\big].
$$

## Expansion

- Write the problem as two coupled Mirrlees problems indexed by work status with the participation threshold $q^*(z)=u(z-T_1+w)-u(z-T_0)$.
- Derive optimality conditions for $T_0$ and $T_1$ and the participation-tax formula in terms of social weights and the participation elasticity.
- Show that social marginal welfare weights fall with $z$ faster for one-earner couples, which yields $\tau^{\prime}<0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Kleven, Kreiner and Saez (2009), The optimal income taxation of couples, Econometrica 77(2), 537-560. Working-paper record of the same paper: [The Optimal Income Taxation of Couples, NBER Working Paper 12685 (2006)](https://doi.org/10.3386/w12685)
