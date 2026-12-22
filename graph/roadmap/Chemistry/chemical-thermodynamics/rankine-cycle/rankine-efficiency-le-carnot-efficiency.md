# Ideal Rankine efficiency is at most the Carnot efficiency

Take the setting of [Thermal efficiency of the ideal Rankine cycle from the state enthalpies](rankine-efficiency-from-enthalpies.md),
with $q_{\mathrm{in}} = h_3 - h_2 > 0$, $q_{\mathrm{out}} = h_4 - h_1$, $w_{\mathrm{net}} = q_{\mathrm{in}} - q_{\mathrm{out}}$ and
$\eta = w_{\mathrm{net}} / q_{\mathrm{in}}$. Let $T_C$ and $T_H$ be real numbers with $0 < T_C \le T_H$, and assume the Clausius
inequality for the cycle in the form

$$\frac{q_{\mathrm{in}}}{T_H} - \frac{q_{\mathrm{out}}}{T_C} \le 0 .$$

Then $\eta \le 1 - T_C / T_H$, the [Carnot efficiency](../entropy-heat-engines-and-the-third-law/carnot-efficiency.md) for the
temperatures $T_C \le T_H$. The Clausius inequality enters as a hypothesis, the second-law input.

## Depends on

- [Thermal efficiency of the ideal Rankine cycle from the state enthalpies](rankine-efficiency-from-enthalpies.md)
- [Carnot efficiency of a reversible engine](../entropy-heat-engines-and-the-third-law/carnot-efficiency.md)

## Proof depends on

- [Engine efficiency is at most the Carnot efficiency](../entropy-heat-engines-and-the-third-law/engine-efficiency-le-carnot-efficiency.md): apply it with absorbed heat $q_{\mathrm{in}}$, rejected heat $q_{\mathrm{out}}$ and work $w_{\mathrm{net}}$.

## Remarks

Other pages state these related results. [Ideal Rankine efficiency from the mean temperatures of heat addition and
rejection](rankine-efficiency-from-mean-temperatures.md) gives the same bound from mean temperatures of heat addition and rejection
that lie between $T_C$ and $T_H$.

## Sources

- E. M. Greitzer, Z. S. Spakovszky and I. A. Waitz, *16.Unified: Thermodynamics and Propulsion*, MIT course notes, version 6.2, fall 2008, <https://web.mit.edu/16.unified/www/FALL/thermodynamics/notes/notes.html>: Section 8.5, for the comparison of the Rankine cycle's efficiency with that of a Carnot cycle between the same highest and lowest temperatures; the bound under the Clausius hypothesis above is derived here from the linked engine bound.
- M. J. Moran and H. N. Shapiro, *Fundamentals of Engineering Thermodynamics*, 6th edition, Wiley, 2008, for vapour power cycles (not read; unverified).
