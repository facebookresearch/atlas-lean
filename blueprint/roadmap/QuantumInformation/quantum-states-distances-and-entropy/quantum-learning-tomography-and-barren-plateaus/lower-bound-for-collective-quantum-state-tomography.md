# Lower bound for collective quantum state tomography

Collective quantum state tomography of rank-$r$ states on $\mathbb{C}^d$ to trace distance $\varepsilon/2$ needs $\Omega\bigl(dr(1-\varepsilon)^2 / (\varepsilon^2 \ln(d/(r\varepsilon)))\bigr)$ copies, and $\Omega(d^2(1-\varepsilon)^2/\varepsilon^2)$ copies for full-rank states.

Let $\varepsilon, \eta \in (0, 1)$ and let $1 \le r \le d$.

(Haah–Harrow–Ji–Wu–Yu 2017, Theorem 3) Suppose a POVM $\{M_\sigma\,d\sigma\}$ on $(\mathbb{C}^d)^{\otimes n}$ satisfies, for every density operator $\rho$ on $\mathbb{C}^d$ of rank at most $r$,

$$
\int_{\frac{1}{2}\|\sigma - \rho\|_1 \le \varepsilon/2} \operatorname{tr}\bigl[M_\sigma\, \rho^{\otimes n}\bigr]\,d\sigma \ge 1 - \eta.
$$

Then $n \ge C\,\frac{d r}{\varepsilon^2}\,\frac{(1 - \varepsilon)^2}{\ln(d / (r\varepsilon))}$ for a constant $C > 0$ depending only on $\eta$. If in addition $r = d$, then $n \ge C\,\frac{d^2}{\varepsilon^2}(1 - \varepsilon)^2$ for a constant $C > 0$ depending only on $\eta$.

## Proof sketch

Construct a packing net of $\exp(\Omega(dr))$ rank-$r$ states at pairwise trace distance $\ge 2\varepsilon$ inside an $O(\varepsilon)$-ball around $I_r/r \oplus 0$ whose Holevo information on $n$ copies is $O(n\varepsilon^2)$, and apply Fano's inequality with Holevo's theorem to force $n\varepsilon^2 = \Omega\bigl(dr / \ln(d/(r\varepsilon))\bigr)$.

## Depends on

- [Trace norm and trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Holevo's theorem](../../quantum-shannon-theory/holevo-s-theorem.md)

## Sources

- J. Haah, A. W. Harrow, Z. Ji, X. Wu and N. Yu, *Sample-optimal tomography of quantum states*, IEEE Trans. Inform. Theory 63 (2017), 5628–5641, Theorem 3. <https://doi.org/10.1109/TIT.2017.2719044>
