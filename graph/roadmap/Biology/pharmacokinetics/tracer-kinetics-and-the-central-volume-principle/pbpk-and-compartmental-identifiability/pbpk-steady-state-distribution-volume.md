# Steady-state volume of distribution in a perfusion-limited PBPK model

When drug elimination occurs only from the central blood pool of a perfusion-limited PBPK model, the steady-state volume of distribution equals the blood volume plus the partition-weighted sum of all organ volumes, independently of organ blood flows.

**Theorem.** Consider the [perfusion-limited PBPK model](perfusion-limited-pbpk-model.md) with positive parameters $V_b, V_i, Q_i, K_{p,i} > 0$ ($i = 1, \dots, m$), zero peripheral organ clearance ($CL_{\mathrm{int},i} = 0$ for every $i = 1, \dots, m$), and positive central-blood clearance $CL_b > 0$.

**1. (Constant-infusion steady state.)** Under a constant infusion rate $u(t) \equiv u_0 > 0$, the system has a unique equilibrium $(C_b^*, C_1^*, \dots, C_m^*)$ given by

$$C_b^* = \frac{u_0}{CL_b}, \qquad C_i^* = K_{p,i}\,C_b^* \qquad (i = 1, \dots, m).$$

**2. (Steady-state volume of distribution.)** The ratio of total equilibrium drug amount in the body $A_{\mathrm{ss}} = V_b C_b^* + \sum_{i=1}^m V_i C_i^*$ to equilibrium blood concentration $C_b^*$ equals

$$V_{\mathrm{ss}} := \frac{A_{\mathrm{ss}}}{C_b^*} = V_b + \sum_{i=1}^m V_i\,K_{p,i}.$$

**3. (Bolus mean-residence-time identity.)** Following an intravenous bolus of amount $D > 0$ into blood ($u \equiv 0$, $C_b(0) = D/V_b$, $C_i(0) = 0$), the integrated blood exposure satisfies $\int_0^\infty C_b(t)\,dt = D / CL_b$ and

$$\mathrm{MRT} := \frac{\int_0^\infty t\,C_b(t)\,dt}{\int_0^\infty C_b(t)\,dt} = \frac{V_{\mathrm{ss}}}{CL_b}.$$

**Proof sketch.** Setting all derivatives to zero with $CL_{\mathrm{int},i} = 0$ gives $Q_i(C_b^* - C_i^*/K_{p,i}) = 0$, hence $C_i^* = K_{p,i} C_b^*$ because $Q_i > 0$. Substituting into the blood balance cancels $\sum_i Q_i C_b^* = Q_{\mathrm{CO}} C_b^*$ and leaves $u_0 - CL_b C_b^* = 0$, yielding (1) and directly $V_{\mathrm{ss}} = A_{\mathrm{ss}} / C_b^* = V_b + \sum_i V_i K_{p,i}$ (2). For (3), the compartmental amount-balance matrix $M$ is Metzler, irreducible (every organ exchanges symmetrically with blood via $Q_i > 0$), and weakly column-diagonally dominant with strict column leak $CL_b / V_b > 0$ in the blood column, hence Hurwitz by Taussky's theorem; all bolus solutions therefore decay exponentially. Integrating the linear system over $[0, \infty)$ gives $CL_b \int_0^\infty C_b = D$ and $\int_0^\infty C_i = K_{p,i} \int_0^\infty C_b$, and integrating $t$ times the total mass balance $\frac{d}{dt}(V_b C_b + \sum_i V_i C_i) = -CL_b C_b$ by parts gives

$$CL_b \int_0^\infty t\,C_b(t)\,dt = \int_0^\infty \Bigl(V_b C_b(t) + \sum_{i=1}^m V_i C_i(t)\Bigr)\,dt = V_{\mathrm{ss}} \int_0^\infty C_b(t)\,dt.$$

## Depends on

- [Perfusion-limited physiologically-based pharmacokinetic model](perfusion-limited-pbpk-model.md)

## Proof depends on

- [Perfusion-limited physiologically-based pharmacokinetic model](perfusion-limited-pbpk-model.md)

## Sources

- L. M. Berezhkovskiy, "Volume of distribution at steady state for a linear pharmacokinetic system with peripheral elimination", *Journal of Pharmaceutical Sciences* 93(6) (2004), 1628–1640 (non-eliminating peripheral limit $V_{\mathrm{ss}} = V_b + \sum_i V_i K_{p,i}$), <https://doi.org/10.1002/jps.20073>.
- M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics: Concepts and Applications*, 4th ed., Lippincott Williams & Wilkins (2011), Chapter 5, <https://www.worldcat.org/oclc/641536410>.
