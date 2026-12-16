# Obligate cheaters drive a public-good chemostat to washout

**Model.** In a chemostat with dilution rate $D(t)$ and inflow concentration $S_0(t)$ of an unprocessed
nutrient $S$, an extracellular enzyme $E$ converts $S$ into a processed nutrient $P$ at rate $G(E, S)$. A
cooperator $X_1$ and an obligate cheater $X_2$ consume $P$ at the same per capita rate
$\frac{1}{\gamma} F(P)$ with the same yield $\gamma$; the cooperator puts a fraction $q \in (0, 1)$ of its
uptake into growth and $1 - q$ into enzyme, the cheater makes no enzyme:

$$\begin{aligned}
\dot{S} &= D(t)\bigl(S_0(t) - S\bigr) - G(E, S), &
\dot{P} &= G(E, S) - \tfrac{1}{\gamma}(X_1 + X_2) F(P) - D(t) P, \\
\dot{E} &= (1 - q) X_1 F(P) - D(t) E, &
\dot{X}_1 &= X_1 \bigl(q F(P) - D(t)\bigr), \qquad \dot{X}_2 = X_2 \bigl(F(P) - D(t)\bigr).
\end{aligned}$$

**Hypotheses.** (H1) $G$ and $F$ are $C^1$ and nonnegative with $G(0, S) = G(E, 0) = 0$ and $F(0) = 0$.
(H2) $D$ and $S_0$ are continuous, with $0 < \underline{D} \le D(t) \le \overline{D}$ and
$0 < \underline{S}_0 \le S_0(t) \le \overline{S}_0$ for all $t \ge 0$.

**Theorem (tragedy of the commons).** Under (H1) and (H2), for every solution on $[0,\infty)$ with a nonnegative
initial state and $X_2(0) > 0$,

$$\bigl(P(t), E(t), X_1(t), X_2(t)\bigr) \to (0, 0, 0, 0) \quad (t \to \infty).$$

**Enzyme-substrate complex.** Suppose instead that the enzyme acts through one intermediate complex
$C$, $S + E \rightleftharpoons C \to P + E$, with nonnegative mass-action rate constants $k_1$ and
$k_{-1}$ for the reversible step and $k_2$ for the second step. In the scaled variables $s = S$,
$p = P$, $e = E / \gamma$, $x_1 = X_1 / \gamma$, $x_2 = X_2 / \gamma$, with the complex
concentration $c$ and $f = F$, the model is

$$\begin{aligned}
\dot{s} &= D(t)\bigl(S_0(t) - s\bigr) - k_1 e s + k_{-1} c, &
\dot{p} &= k_2 c - (x_1 + x_2) f(p) - D(t) p, \\
\dot{e} &= (1 - q) x_1 f(p) - k_1 e s + k_{-1} c + k_2 c - D(t) e, &
\dot{c} &= k_1 e s - k_{-1} c - k_2 c - D(t) c, \\
\dot{x}_1 &= x_1 \bigl(q f(p) - D(t)\bigr), &
\dot{x}_2 &= x_2 \bigl(f(p) - D(t)\bigr).
\end{aligned}$$

If $f$ satisfies the conditions on $F$ in (H1) and (H2) holds, then for every solution on
$[0,\infty)$ with a nonnegative initial state and $x_2(0) > 0$,

$$\bigl(p(t), e(t), c(t), x_1(t), x_2(t)\bigr) \to (0, 0, 0, 0, 0) \quad (t \to \infty).$$

## Depends on

None.

## Expansion

In the scaled variables of S1 Appendix, the total mass $m=s+p+e+x_1+x_2$ satisfies $\dot m=D(t)(S_0(t)-m)$, so the nonnegative concentrations are bounded. With $x_2(0)>0$, $x_2$ stays positive and $x_1/x_2^q$ decays at rate $(1-q)D(t)$, including the case where this ratio starts at zero. Thus $x_1\to0$. The difference $(1-q)x_1/q-e$ decays at rate $D(t)$, so $e\to0$. Comparison in the processed-nutrient equation and then the cheater equation gives $p,x_2\to0$.

For the model with one complex, the same mass comparison uses $m=s+p+e+2c+x_1+x_2$, and the difference uses $e+c$ in place of $e$. Both $e$ and $c$ tend to zero because they are nonnegative and their sum tends to zero (S2 Appendix).

## Sources

- M. Schuster, E. Foxall, D. Finch, H. Smith, P. De Leenheer, "Tragedy of the commons in the
  chemostat", PLoS ONE 12 (2017) e0186119, Eqs. 1-11 and Theorem 1 (proofs in S1 and S2 Appendices; the scaled variables in S1 Appendix),
  <https://doi.org/10.1371/journal.pone.0186119> (PMC5737893).
