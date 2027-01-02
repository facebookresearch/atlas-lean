# Kleven-Kreiner-Saez negative jointness in couple taxation

In the optimal taxation of couples whose primary earner chooses earnings and whose secondary earner chooses whether to work, the effective tax on the secondary earner's work is weakly lower for couples with a more able, and so higher-earning, primary earner. It is the wage less the couple's gain in utility from this work before the cost of participation, with the primary earner's earnings free to adjust.

**Setting.** A couple has primary ability $n$ with density $f>0$ on $[\underline n,\bar n]$, $0<\underline n<\bar n<\infty$, and a secondary participation cost $q\ge0$ drawn independently of $n$ from a continuous distribution $P$. The primary earner chooses earnings $z$ at disutility $n\,h(z/n)$, with $h$ smooth, increasing and strictly convex; the secondary earner earns a fixed $w>0$ if working. The tax is $T_0(z)$ if the secondary earner stays home and $T_1(z)$ if working, and couple utility is $c-n\,h(z/n)-q\cdot\mathbf 1[\text{work}]$, linear in consumption. The planner maximizes the expectation of a strictly increasing, concave transform of couple utility subject to a revenue requirement. At equal earnings the participation tax is $T_1(z)-T_0(z)$. The two kinds of couples may choose different earnings $z_1(n)$ and $z_0(n)$, so the theorem compares them at equal ability, by the effective participation wedge $\tau(n)=w-(V_1(n)-V_0(n))$. Here $V_1(n)$ and $V_0(n)$ are the couple's utilities with and without the secondary earner's work, before the participation cost and at the best primary earnings. Beside the tax bills the wedge contains the changes in primary earnings and in their disutility.

**Fixed earnings.** For comparison, let primary earnings $z$ be fixed and couple utility be $u(c)-h(z/n)-q\cdot\mathbf 1[\text{work}]$ with $u$ strictly increasing and strictly concave. Then working is weakly preferred if and only if $q\le u(z+w-T_1(z))-u(z-T_0(z))$. This is not the threshold for optimally chosen earnings, and no monotonicity is claimed for this model.

**Theorem (Kleven, Kreiner and Saez 2009).** Use the quasilinear work-cost model of Kleven, Kreiner and Saez (2009), Section 2, including Assumptions 1–4 of Proposition 3 and their no-bunching condition. At the optimum the marginal rate on the primary earner conditional on the secondary earner working is weakly below the rate for the same primary ability conditional on the secondary earner not working. The effective participation wedge, indexed by primary ability under the optimal allocation, is weakly nonincreasing:

$$
\frac{d\tau(n)}{dn}\le0\quad\text{where the derivative exists},\qquad \tau(n)=w-\big[(z_1(n)+w-T_1(z_1(n))-n\,h(z_1(n)/n))-(z_0(n)-T_0(z_0(n))-n\,h(z_0(n)/n))\big].
$$

## Expansion

- Write the problem as two coupled Mirrlees problems indexed by work status with the participation threshold $\bar q(n)=V_1(n)-V_0(n)=w-\tau(n)$, where $V_1(n)$ and $V_0(n)$ are the two terms in round brackets in $\tau(n)$.
- Derive optimality conditions for $T_0$ and $T_1$ and the formula for the participation wedge in terms of social weights and the participation elasticity.
- For a tax with constant participation tax, show that social marginal welfare weights fall with ability at least as fast for one-earner couples as for two-earner couples. With the further assumptions this gives $T_1'(z_1(n))\le T_0'(z_0(n))$ at the optimum.
- The first-order condition $1-T_j'(z_j(n))=h'(z_j(n)/n)$ then gives $z_1(n)\ge z_0(n)$. By the envelope theorem $V_j'(n)=g(z_j(n)/n)$ with $g(x)=xh'(x)-h(x)$ nondecreasing, so $\tau'(n)=V_0'(n)-V_1'(n)\le0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Kleven, Kreiner and Saez (2009), The optimal income taxation of couples, Econometrica 77(2), 537-560. Working-paper record of the same paper: [The Optimal Income Taxation of Couples, NBER Working Paper 12685 (2006)](https://doi.org/10.3386/w12685)
