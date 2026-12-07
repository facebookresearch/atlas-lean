# Rectangular unrotated $XZZX$ surface code aspect ratio at finite bias

For an unrotated rectangular $d_x \times d_z$ $XZZX$ surface code ($d_x d_z + (d_x - 1)(d_z - 1)$ qubits) under the leading-order minimum-weight-chain sub-threshold scaling model with bias $\eta = p_Z / (p_X + p_Y) \gg 1$, balancing logical $X$ and $Z$ errors selects $d_z / d_x \approx \ln(p_{0,X}/p_{XY}) / \ln(p_{0,Z}/p_{ZY})$.

Consider an unrotated ($45^\circ$-oriented) rectangular $d_x \times d_z$ planar $XZZX$ surface code ($n = d_x d_z + (d_x - 1)(d_z - 1)$ data qubits, $k = 1$, with $Z$-distance $d_Z = d_z$ across $d_x$ parallel horizontal chains and $X$-distance $d_X = d_x$ across $d_z$ parallel vertical chains) under i.i.d. biased Pauli noise $(p_X, p_Y, p_Z)$ with $p_{ZY} = p_Z + p_Y$, $p_{XY} = p_X + p_Y$, and bias $\eta = p_Z / (p_X + p_Y) \gg 1$.

**(Theorem, Scaling Optimization under Leading-Order Sub-Threshold Ansatz; Bonilla Ataides et al. 2021; Chamberland et al. 2022).** Assume the system operates in the low-error sub-threshold regime ($p_{XY} < p_{0, X}$ and $p_{ZY} < p_{0, Z}$) where minimum-weight error chains along the decoupled axes dominate logical failure, so that the logical $Z$- and $X$-error rates follow the leading-order scaling ansatz

$$
p_{L, Z}(d_x, d_z) = c_Z\, d_x \left(\frac{p_{ZY}}{p_{0, Z}}\right)^{(d_z + 1)/2}, \qquad p_{L, X}(d_x, d_z) = c_X\, d_z \left(\frac{p_{XY}}{p_{0, X}}\right)^{(d_x + 1)/2},
$$

for positive constants $c_Z, c_X > 0$ and effective threshold scales $p_{0, Z}, p_{0, X} > 0$.

**(1) Optimal rectangular aspect ratio.** To achieve both $p_{L, Z}(d_x, d_z) \le \varepsilon / 2$ and $p_{L, X}(d_x, d_z) \le \varepsilon / 2$ for a target logical error rate $\varepsilon \in (0, 1)$, minimizing the data-qubit count $n = d_x d_z + (d_x - 1)(d_z - 1) = \Theta(d_x d_z)$ sets $p_{L, Z} \approx p_{L, X} \approx \varepsilon / 2$ and yields the asymptotic aspect ratio

$$
\frac{d_z}{d_x} = \frac{\ln(p_{0, X} / p_{XY})}{\ln(p_{0, Z} / p_{ZY})}\bigl(1 + o(1)\bigr) \qquad (\varepsilon \to 0^+).
$$

When $p_Y \le p_X \ll p_Z$, $p_{ZY} / p_{XY} = \eta + O(1)$, so

$$
\frac{d_z}{d_x} = \left(1 + \frac{\ln\eta + \ln(p_{0, X} / p_{0, Z})}{\ln(p_{0, Z} / p_{ZY})}\right)\bigl(1 + o(1)\bigr).
$$

**(2) Qubit-count reduction.** For large bias $\eta \gg 1$ with $p_{0, Z} / p_{ZY}$ fixed, $d_x$ shrinks by a factor $\Theta\bigl(1 + \frac{\ln \eta}{\ln(p_{0, Z} / p_{ZY})}\bigr)$ relative to a square $d_z \times d_z$ patch, reducing the data-qubit count $n = \Theta(d_x d_z)$ by the same multiplicative factor (and collapsing to the 1D repetition code $d_x = 1$ once $c_X d_z p_{XY} \le \varepsilon / 2$).

## Proof sketch

Taking logarithms of $c_Z d_x (p_{ZY} / p_{0, Z})^{(d_z + 1)/2} = \varepsilon / 2$ and $c_X d_z (p_{XY} / p_{0, X})^{(d_x + 1)/2} = \varepsilon / 2$ yields

$$
d_z = \frac{2 \ln(2 c_Z d_x / \varepsilon)}{\ln(p_{0, Z} / p_{ZY})} - 1, \qquad d_x = \frac{2 \ln(2 c_X d_z / \varepsilon)}{\ln(p_{0, X} / p_{XY})} - 1.
$$

As $\varepsilon \to 0^+$, $\ln(d_x) = O(\log\log(1/\varepsilon)) = o(\ln(1/\varepsilon))$ and $\ln(d_z) = o(\ln(1/\varepsilon))$, so the ratio $d_z / d_x$ converges to $\ln(p_{0, X} / p_{XY}) / \ln(p_{0, Z} / p_{ZY})$. Writing $\ln(p_{0, X}/p_{XY}) = \ln(p_{0, Z}/p_{ZY}) + \ln(p_{ZY}/p_{XY}) + \ln(p_{0, X}/p_{0, Z})$ gives the explicit $\ln\eta$ expression.

## Depends on

- [Exact $50\%$ pure-dephasing threshold of the $XZZX$ surface code](xzzx-surface-code-fifty-percent-pure-dephasing-threshold.md)
- [Parameters of the planar surface code](../topological-codes/planar-surface-code-parameters.md)

## Proof depends on

- [One-dimensional decoupling of the $XZZX$ surface code under pure dephasing](xzzx-surface-code-one-dimensional-decoupling-under-pure-dephasing.md)
- [Threshold for minimum-weight decoding of the toric code](../topological-codes/threshold-for-minimum-weight-decoding-of-the-toric-code.md)

## Sources

- J. P. Bonilla Ataides, D. K. Tuckett, S. D. Bartlett, S. T. Flammia and B. J. Brown, *The XZZX surface code*, Nat. Commun. 12 (2021), 2172, Results. [https://doi.org/10.1038/s41467-021-22274-1](https://doi.org/10.1038/s41467-021-22274-1)
- C. Chamberland et al., *Building a Fault-Tolerant Quantum Computer Using Concatenated Cat Codes*, PRX Quantum 3 (2022), 010329, Section IV. [https://doi.org/10.1103/PRXQuantum.3.010329](https://doi.org/10.1103/PRXQuantum.3.010329)
