# Tubuloglomerular feedback model of a short-loop nephron with compliant walls

A model of fluid flow and chloride transport along a short-loop nephron, from the entrance of the proximal tubule at
$x = 0$ to the end of the collecting duct at $x = L_0$. The loop, consisting of proximal tubule, descending limb and thick
ascending limb, occupies $0 \le x \le 2L$, with $L_0 = 5L$. The macula densa sits at $x = 2L$. The unknowns are the tubular
fluid pressure $P(x, t)$, the flow rate $Q(x, t)$ and, on the loop, the chloride concentration $C(x, t)$:

$$\frac{\partial P}{\partial x} = -\frac{8\mu}{\pi R(x, t)^4}\, Q, \qquad
\frac{\partial Q}{\partial x} = -2\pi R(P)\, \frac{dR}{dP}\, \frac{\partial P}{\partial t} - \Phi(x, t), \qquad 0 \le x \le L_0,$$

$$\frac{\partial}{\partial t}\bigl(\pi R(P)^2 C\bigr) = -\frac{\partial}{\partial x}(QC)
- 2\pi R_{ss}(x)\left(\frac{V_{\max}(x)\, C}{K_M + C} + \kappa(x)\bigl(C - C_e(x)\bigr)\right), \qquad 0 \le x \le 2L .$$

The walls are compliant, with radius linear in the transmural pressure,

$$R(P) = \alpha\,(P - P_e) + \beta(x),$$

where $\alpha$ is the compliance (one value for the proximal tubule and descending limb and another for the thick
ascending limb), $P_e$ the interstitial pressure and $\beta$ the unpressurized radius. Solute transport scales with the
steady-state radius $R_{ss}(x)$, not the instantaneous one. The chloride entering the loop is fixed, $C(0, t) = C_o$, and
the outflow pressure $P(L_0, t) = P_1$ is fixed. Tubuloglomerular feedback sets the inflow pressure from the delayed
macula densa concentration:

$$P(0, t) = \bar P_o + K_1 \tanh\bigl(K_2\,(C_{op} - C(2L, t - \tau))\bigr),$$

with delay $\tau \ge 0$, target concentration $C_{op}$, and gain parameters $K_1 > 0$ (half the range of pressure variation)
and $K_2 > 0$. The source defines $K_2 = -\gamma/(K_1 C_{ss}'(2L))$ from the loop gain $\gamma$, and states that
$\gamma > 0$ because $C_{ss}'(2L) < 0$. The positivity of $K_2$ is this page's inference from those statements. The transmural water flux is
piecewise constant in $x$ and proportional to the inflow, with lengths $L_C$ (proximal convoluted tubule) and $L_D$ (short
descending limb), $L = L_C + L_D$, and $x_w = L_C + 0.6\,L_D$ the position where the water-impermeable segment of the descending
limb begins:

$$\Phi(x, t) = \begin{cases} \dfrac{2}{3}\,\dfrac{Q(0, t)}{L_C}, & 0 \le x < L_C, \\[1.5ex]
\dfrac{1}{10}\,\dfrac{Q(0, t)}{0.6\,L_D}, & L_C < x < x_w, \\[1.5ex] 0, & x_w < x \le L_0 . \end{cases}$$

The values of $\Phi$ at the two switch points $x = L_C$ and $x = x_w$ are not defined on this page. The displayed equations using $\Phi$ are therefore imposed away from those points; no pointwise interface convention is supplied.

The interstitial chloride rises from $C_{e,o}$ in the cortex to $C_{e,1}$ at the loop bend and is symmetric about $x = L$:

$$C_e(x) = C_{e,o}\bigl(A_1 e^{A_3 x/L} + A_2\bigr) \text{ for } 0 \le x \le L, \qquad C_e(x) = C_e(2L - x) \text{ for } L < x \le 2L,$$

with $A_3 = 2$, $A_1 = (1 - C_{e,1}/C_{e,o})/(1 - e^{A_3})$ and $A_2 = 1 - A_1$. The unpressurized radius $\beta$ is piecewise
constant, joined by cubic interpolants with zero end slopes. The source calibrates the remaining parameters to rat data.

**Domain (page restrictions).** The page also assumes:
- $\mu > 0$;
- $R(P) > 0$ wherever the equations are used, since $R^4$ is a denominator;
- $L_C, L_D > 0$, $K_M > 0$, $C \ge 0$ and $C_{e,o} > 0$.

Solutions are assumed regular enough for the written derivatives to exist; the source names no function class.

## Depends on

- [Pump power and the Poiseuille pipe law](../../../../Physics/fluid-mechanics/pipe-flow-networks/pump-power-and-the-poiseuille-pipe-law.md), for the pressure–flow relation
- [Michaelis–Menten rate law](../../../systems-biology/enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/mm-rate.md), for the saturable transport rate

## Proof depends on

## Context

This page was checked clause by clause on 2026-12-01 against the original JATS of the author manuscript. The display
equations (1)–(9) were read as MathML trees. The text clauses are those of Section 2 and its Model parameters
subsection, and the $K_2$ definition comes from Table 1. The source states $x_w = L_C + 0.6\,L_D$ in its paragraph on $\beta$,
and Table 1 lists $x_\omega = 0.42$ cm.

Two points are this page's own:
- **Positive compliances.** The source's base-case compliances are positive; it states no sign condition.
- **The sign of $K_2$.** Its positivity is inferred, as stated above.

The source prints the second branch of the interstitial profile as $C_{e,o}(-x + 2L)$, while stating that the profile is
symmetric about the loop bend. This page reads it as $C_e(2L - x)$. The source writes the three branches of the water-flux profile on closed
intervals that share the endpoints $L_C$ and $x_w$, where the branch values differ, so the switching values are left
undefined above. The gain–delay stability boundaries and the
distal-delivery results of the source are computed numerically and are not stated here.

## Sources

- H. Ryu and A. T. Layton, "Tubular fluid flow and distal NaCl delivery mediated by tubuloglomerular feedback in the rat
  kidney", *Journal of Mathematical Biology* 68(4), 1023–1049 (2014; online 2013), <https://doi.org/10.1007/s00285-013-0667-5>;
  PubMed Central NIH author manuscript PMC3757103 (NIHMS460297), original JATS XML retrieved through NCBI E-utilities efetch (logged HTTP 200, matching byte count)
  (150,004 bytes, sha256 decb0cdd4d4a49d0b27fefee92b6701f0d60e254814aa01d196758180c4efe3e): Section 2, Eqs. (1)–(9),
  Model parameters, and Table 1.
