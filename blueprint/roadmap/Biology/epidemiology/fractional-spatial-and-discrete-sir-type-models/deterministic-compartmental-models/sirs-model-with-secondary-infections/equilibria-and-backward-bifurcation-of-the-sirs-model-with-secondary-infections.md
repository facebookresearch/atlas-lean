# Equilibria and backward bifurcation of the SIRS model with secondary infections

**Model.** Split a closed population (normalized to size $1$) into totally susceptible $S$, primary infected $I$, temporarily immune $T$, partially susceptible $P$, secondary infected $Y$ and fully immune $R = 1 - S - I - T - P - Y$. With positive parameters $\beta$ (transmission), $\alpha$ (relative infectiousness of secondary infections), $\nu$ (relative susceptibility of $P$), recovery rates $\gamma_1, \gamma_2$, loss of temporary immunity at rate $\varepsilon$, and loss of partial and full protection both at rate $\delta\varepsilon$ ($0 < \delta, \varepsilon \ll 1$), the reduced system is

$$
\begin{aligned}
S' &= -\beta S(I + \alpha Y) + \delta\varepsilon P, \\
I' &= \beta S(I + \alpha Y) - \gamma_1 I, \\
T' &= \gamma_1 I - \varepsilon T, \\
P' &= \delta\varepsilon + \varepsilon T (1 - \delta) - \nu\beta P (I + \alpha Y) - \delta\varepsilon (S + I + 2P + Y), \\
Y' &= \nu\beta P (I + \alpha Y) - \gamma_2 Y .
\end{aligned}
$$

**Results.**
1. The simplex $\Delta = \{(S, I, T, P, Y) \ge 0 : S + I + T + P + Y \le 1\}$ is forward invariant.
2. The basic reproduction number is $\mathcal{R}_0 = \beta / \gamma_1$; it depends only on the primary flow $S \to I \to T$. The disease-free equilibrium (DFE) is locally asymptotically stable if $\mathcal{R}_0 < 1$ and unstable if $\mathcal{R}_0 > 1$.
3. *(Global stability.)* If $\gamma_1 \le \gamma_2$, $\mathcal{R}_0 < 1$ and $\alpha\nu < 1/\mathcal{R}_0$, the DFE is globally exponentially stable on $\Delta$.
4. *(Endemic equilibria.)* If $\mathcal{R}_0 > 1$ there is a unique endemic (positive) equilibrium. Let $\mathcal{R}_0 < 1$, put $Q = \gamma_2/(\gamma_1\alpha\nu)$, and fix all parameters other than $\delta$. If

$$
Q < 1
\quad\text{and}\quad
\mathcal{R}_0 > Q(1 - 2\nu Q) + 2Q\sqrt{\nu - \nu Q(1 - \nu Q)},
$$

then for all sufficiently small $\delta > 0$ there are two endemic equilibria. If either inequality holds strictly in the reverse direction, then for all sufficiently small $\delta > 0$ there is no endemic equilibrium. The first condition reads $\alpha\nu > \gamma_2/\gamma_1$.

The two conditions follow the source's Appendix A, (45) and (47).

In that regime endemic states coexist with the locally stable DFE below threshold, the signature of a backward bifurcation at $\mathcal{R}_0 = 1$.

## Remarks

**The source's version.** Theorem 5 prints the second condition, display (9), as "$\mathcal{R}_{0}>\;2\dfrac{\gamma_{2}}{\gamma_{1}\alpha\nu}\left(\dfrac{1}{2}-\dfrac{\gamma_{2}}{\gamma_{1}\alpha\nu}+\sqrt{\nu-\dfrac{\gamma_{2}}{\gamma_{1}\alpha}\left(1-\dfrac{\gamma_{2}}{\gamma_{1}\alpha}\right)}\right)$" (display set inline). As printed, it fails: see the Expansion.

## Expansion

- Check (derived, not stated in the source) that display (9) as printed differs from the condition of Appendix A, (45) and (47), which the statement follows: its first term should read $\tfrac12 - \gamma_2/(\gamma_1\alpha)$, as in (47).

## Depends on

- [Basic reproduction number of the next-generation matrix](../../../reproduction-numbers/next-generation-matrix-and-the-basic-reproductio/r0.md)

## Sources

- Panagiotis Kaklamanos, Andrea Pugliese, Mattia Sensi and Sara Sottile, "A Geometric Analysis of the SIRS Model with Secondary Infections", *SIAM Journal on Applied Mathematics* 84 (2024), 661–686, <https://doi.org/10.1137/23m1565632>. Preprint version: arXiv:2304.03793 (2023), Section 2 (model), Propositions 1–2, Lemma 3, Theorems 4–5 (display (9)), Appendix A ((44)–(47), proof of Theorem 5), as read in the arXiv HTML rendering (ar5iv), <https://doi.org/10.48550/arXiv.2304.03793>.
