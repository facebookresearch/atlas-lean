# Ideal Rankine efficiency from the mean temperatures of heat addition and rejection

Take the setting of [Thermal efficiency of the ideal Rankine cycle from the state enthalpies](rankine-efficiency-from-enthalpies.md),
with $q_{\mathrm{in}} = h_3 - h_2 > 0$, $q_{\mathrm{out}} = h_4 - h_1$ and $\eta = 1 - q_{\mathrm{out}} / q_{\mathrm{in}}$, and let
$s_1, s_2, s_3, s_4$ be real numbers, the specific entropies of the fluid at the four states. Assume that the pump and the turbine are
isentropic, $s_2 = s_1$ and $s_4 = s_3$, and that $s_2 < s_3$. Define the mean temperatures of heat addition and of heat rejection by

$$T_{\mathrm{in}} = \frac{q_{\mathrm{in}}}{s_3 - s_2}, \qquad T_{\mathrm{out}} = \frac{q_{\mathrm{out}}}{s_4 - s_1} .$$

Then $s_4 - s_1 = s_3 - s_2 > 0$, $T_{\mathrm{in}} > 0$ and

$$\eta = 1 - \frac{T_{\mathrm{out}}}{T_{\mathrm{in}}} .$$

If moreover $T_C$ and $T_H$ are real numbers with $0 < T_C \le T_{\mathrm{out}}$ and $T_{\mathrm{in}} \le T_H$, then
$\eta \le 1 - T_C / T_H$, the [Carnot efficiency](../entropy-heat-engines-and-the-third-law/carnot-efficiency.md) for the
temperatures $T_C \le T_H$.

## Depends on

- [Thermal efficiency of the ideal Rankine cycle from the state enthalpies](rankine-efficiency-from-enthalpies.md)
- [Carnot efficiency of a reversible engine](../entropy-heat-engines-and-the-third-law/carnot-efficiency.md)

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. In the basic Rankine cycle the heat is rejected at a constant temperature, while
only part of the constant-pressure heat addition is isothermal, so the mean temperature of heat addition is below the highest
temperature of the cycle and the efficiency is below that of a Carnot cycle between the same highest and lowest temperatures; raising
the mean temperature of heat addition, as superheating does, raises the efficiency (Greitzer, Spakovszky and Waitz, Sections 8.5
and 8.6).

## Sources

- E. M. Greitzer, Z. S. Spakovszky and I. A. Waitz, *16.Unified: Thermodynamics and Propulsion*, MIT course notes, version 6.2, fall 2008, <https://web.mit.edu/16.unified/www/FALL/thermodynamics/notes/notes.html>: Section 8.5, for the mean effective temperatures defined from the heat exchanged and the entropy differences, the equality of the two entropy differences from the isentropic compression and expansion, and the efficiency $1 - T_{m1} / T_{m2}$; the notes' states $d, e, b, c$ are states $1, 2, 3, 4$ here, and their $T_{m2}$ and $T_{m1}$ are $T_{\mathrm{in}}$ and $T_{\mathrm{out}}$; the hypothesis $s_2 < s_3$, which makes both mean temperatures well defined, is this page's convention, and the bound under the hypotheses $T_C \le T_{\mathrm{out}}$ and $T_{\mathrm{in}} \le T_H$ is derived here.
