# Lower bound for collective quantum state tomography

Collective quantum state tomography of rank-$r$ states on $\mathbb{C}^d$ to trace distance $\varepsilon$ needs $\Omega\bigl(dr / (\varepsilon^2 \ln(d/(r\varepsilon)))\bigr)$ copies, and $\Omega(d^2/\varepsilon^2)$ copies for full-rank states.

Let $\rho$ be an unknown density operator on $\mathbb{C}^d$ ($d \ge 2$) of rank at most $r \in \{1, \dots, d\}$, and let $\varepsilon \in (0, 1/2)$. A *quantum state tomography algorithm* using $n \ge 1$ copies performs a (possibly collective) POVM on $\rho^{\otimes n}$ and outputs a classical description of a density operator $\hat{\rho}$ such that $\frac{1}{2}\|\hat{\rho} - \rho\|_1 \le \varepsilon$ with probability at least $2/3$.

(Haah–Harrow–Ji–Wu–Yu 2017, Theorem 3) There is a constant $C > 0$ such that every quantum tomography algorithm (even allowing arbitrary collective measurements across all $n$ copies) that learns arbitrary density operators of rank at most $r$ on $\mathbb{C}^d$ to trace distance $\varepsilon$ with probability at least $2/3$ uses

$$
n \ge C\,\frac{d r}{\varepsilon^2}\,\frac{(1 - \varepsilon)^2}{\ln\bigl(d / (r\varepsilon)\bigr)}
$$

copies, and, for full-rank states ($r = d$), $n \ge C\,\frac{d^2}{\varepsilon^2}(1 - \varepsilon)^2$. The source states the accuracy as $\frac{1}{2}\|\hat{\rho} - \rho\|_1 \le \varepsilon/2$, which changes only $C$. For $r < d$ the bound matches the $O(dr/\varepsilon^2)$ upper bound up to the logarithmic factor.

## Proof sketch

Construct a packing net of $\exp(\Omega(dr))$ rank-$r$ states at pairwise trace distance $\ge 2\varepsilon$ inside an $O(\varepsilon)$-ball around $I_r/r \oplus 0$ whose Holevo information on $n$ copies is $O(n\varepsilon^2)$, and apply Fano's inequality with Holevo's theorem to force $n\varepsilon^2 = \Omega\bigl(dr / \ln(d/(r\varepsilon))\bigr)$.

## Depends on

- [Sample-efficient collective quantum state tomography](collective-quantum-state-tomography-sample-complexity.md)
- [Trace norm and trace distance](../density-matrices-and-fidelity/trace-norm-and-trace-distance.md)
- [Positive-operator-valued measurements and the Born rule](../../quantum-operations/povms-and-measurement-readout/povm-and-born-rule.md)

## Proof depends on

- [Holevo's theorem](../../quantum-shannon-theory/holevo-s-theorem.md)

## Sources

- J. Haah, A. W. Harrow, Z. Ji, X. Wu and N. Yu, *Sample-optimal tomography of quantum states*, IEEE Trans. Inform. Theory 63 (2017), 5628–5641, Theorem 3. <https://doi.org/10.1109/TIT.2017.2719044>
