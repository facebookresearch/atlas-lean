# Cheater washout with an enzyme-substrate complex

This page asks what happens to cooperators and obligate cheaters in a public-good chemostat when the enzyme does not convert the nutrient in one step. Here the enzyme first binds the nutrient into an enzyme-substrate complex, which then releases the processed nutrient and the free enzyme.

**Model.** In a chemostat with dilution rate $D(t)$ and inflow concentration $S_0(t)$ of an unprocessed
nutrient $S$, an extracellular enzyme $E$ binds $S$ into an intermediate complex $C$, and the complex
releases a processed nutrient $P$ and the enzyme: $S + E \rightleftharpoons C \to P + E$. The rates are of
mass-action type, with rate constants $k_1 > 0$ and $k_{-1} > 0$ for the forward and backward steps of the
reversible reaction and $k_2 > 0$ for the second reaction. In scaled variables, $s$, $p$, $e$ and $c$ are
the concentrations of $S$, $P$, free $E$ and $C$, and $x_1$ and $x_2$ are the concentrations of a
cooperator and an obligate cheater. Both consume $p$, and $f(p)$ is their common per capita growth rate
function in the scaled variables. The cooperator puts a fraction $q \in (0, 1)$ of its uptake into
growth and $1 - q$ into enzyme, the cheater makes no enzyme:

$$\begin{aligned}
\dot{s} &= D(t)\bigl(S_0(t) - s\bigr) - k_1 e s + k_{-1} c, &
\dot{p} &= k_2 c - (x_1 + x_2) f(p) - D(t) p, \\
\dot{e} &= (1 - q) x_1 f(p) - k_1 e s + k_{-1} c + k_2 c - D(t) e, &
\dot{c} &= k_1 e s - k_{-1} c - k_2 c - D(t) c, \\
\dot{x}_1 &= x_1 \bigl(q f(p) - D(t)\bigr), &
\dot{x}_2 &= x_2 \bigl(f(p) - D(t)\bigr).
\end{aligned}$$

**Hypotheses.** (H1) $f$ is $C^1$ and nonnegative with $f(0) = 0$.
(H2) $D$ and $S_0$ are continuous, with $0 < \underline{D} \le D(t) \le \overline{D}$ and
$0 < \underline{S}_0 \le S_0(t) \le \overline{S}_0$ for all $t \ge 0$.

**Theorem.** The conclusion of [Obligate cheaters drive a chemostat to washout](obligate-cheaters-drive-a-chemostat-to-washout.md) persists when the enzymatic step goes through intermediate enzyme-substrate complexes $S + E \rightleftharpoons C \to P + E$ with mass-action rates: under (H1) and (H2), if $x_2(0) > 0$ then $\bigl(p(t), e(t), x_1(t), x_2(t)\bigr) \to (0, 0, 0, 0)$ as $t \to \infty$.

## Depends on

- [Chemostat equilibria and the washout threshold](../../../chemostat/chemostat-equilibria-and-washout.md)
- [Obligate cheaters drive a chemostat to washout](obligate-cheaters-drive-a-chemostat-to-washout.md)

## Proof depends on

- [Obligate cheaters drive a chemostat to washout](obligate-cheaters-drive-a-chemostat-to-washout.md)

## Expansion

Boundedness comes from conservation of nutrient mass through the processing reaction and the bounded
operating conditions.

## Sources

- M. Schuster, E. Foxall, D. Finch, H. Smith, P. De Leenheer, "Tragedy of the commons in the
  chemostat", PLoS ONE 12 (2017) e0186119, Results, Eqs. (6)-(11), and S2 Appendix,
  <https://doi.org/10.1371/journal.pone.0186119> (PMC5737893).
