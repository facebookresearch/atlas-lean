# Aliferis–Preskill asymmetric concatenated threshold under biased noise

Concatenating an inner distance-$d_1$ phase-flip repetition code (using bias-preserving $\mathrm{CZ}$/preparation gadgets) with an outer general fault-tolerant CSS code yields a rigorous fault-tolerance threshold strictly exceeding the isotropic concatenated threshold when physical dephasing dominates ($\eta \gg 1$).

Consider a local stochastic circuit noise model in which each physical location suffers phase-flip ($Z$) faults at rate at most $\varepsilon_Z > 0$ and non-$Z$ ($X$ or $Y$) faults at rate at most $\varepsilon_X = \varepsilon_Z / \eta$ with bias $\eta \gg 1$, equipped with bias-preserving physical $\mathrm{CZ}$ ($\mathrm{CPHASE}$) gates, $|+\rangle$ preparations, and $X$-basis measurements (on bosonic cat qubits, bias-preserving $\mathrm{CNOT}$ may also be used).

**(Theorem, Aliferis–Preskill 2008, Sections III–V).** Let $\mathcal{C}_{\mathrm{in}} = \mathcal{R}_{d_1}^Z$ ($d_1 \ge 3$ odd) be the inner phase-flip repetition code and let $\mathcal{C}_{\mathrm{out}}$ be an outer $[[n_2, 1, d_2]]$ ($d_2 \ge 3$) CSS stabilizer code supporting universal fault-tolerant computation with isotropic concatenated threshold $p_{\mathrm{th}}^{\mathrm{out}} > 0$.

**(1) Level-1 effective noise symmetrization.** After one level of fault-tolerant encoding into $\mathcal{R}_{d_1}^Z$ using bias-preserving $\mathrm{CZ}$/preparation gadgets, the effective level-1 logical error rates per extended rectangle satisfy

$$
\varepsilon_Z^{(1)} \le A_Z(d_1)\, \varepsilon_Z^{(d_1 + 1)/2}, \qquad \varepsilon_X^{(1)} \le A_X(d_1)\, \varepsilon_X = \frac{A_X(d_1)}{\eta}\, \varepsilon_Z,
$$

where $A_Z(d_1)$ counts malignant sets of $(d_1 + 1)/2$ phase-flip faults and $A_X(d_1) = O(d_1)$ counts single bit-flip locations in a level-1 gadget.

**(2) Rigorous biased-noise threshold theorem.** Choosing the inner repetition length $d_1$ so that $\varepsilon_Z^{(1)} \le \varepsilon_X^{(1)}$ reduces the effective level-1 total error rate to $\varepsilon^{(1)} = \varepsilon_Z^{(1)} + \varepsilon_X^{(1)} \le \frac{2 A_X(d_1)}{\eta} \varepsilon_Z$. Whenever $\varepsilon^{(1)} < p_{\mathrm{th}}^{\mathrm{out}}$—which holds for physical $\varepsilon_Z$ well above $p_{\mathrm{th}}^{\mathrm{out}}$ once $\eta \gg 2 A_X(d_1)$ and $\varepsilon_Z$ lies below the inner repetition-code break-even scale $A_Z(d_1)^{-2/(d_1 - 1)}$—concatenating $\mathcal{C}_{\mathrm{out}}$ for $L = O(\log\log(|C|/\delta))$ further levels drives the logical circuit error below any $\delta > 0$ with polylogarithmic overhead. In Aliferis–Preskill (2008, Section V), explicit malignant-pair counting yields a rigorous threshold lower bound exceeding $0.5\%$ for $\eta \ge 10^4$ (fivefold above their isotropic bound).

## Proof sketch

Inside a level-1 extended rectangle of $\mathcal{R}_{d_1}^Z$, bias preservation of $\mathrm{CZ}$ (which commutes with all $Z$ errors) ensures that physical $Z$-faults never convert into $X$-faults, so at least $(d_1 + 1)/2$ independent $Z$-faults are required to induce a level-1 logical $Z$-error, giving $\varepsilon_Z^{(1)} \le A_Z(d_1) \varepsilon_Z^{(d_1 + 1)/2}$. A single $X$-fault anywhere among the $O(d_1)$ locations in the rectangle can trigger a level-1 logical $X$-error, giving $\varepsilon_X^{(1)} \le A_X(d_1) \varepsilon_X = (A_X(d_1)/\eta)\varepsilon_Z$. For large $\eta$, choosing $d_1$ large enough that $A_Z(d_1)\varepsilon_Z^{(d_1 + 1)/2} \le (A_X(d_1)/\eta)\varepsilon_Z$ while $(2 A_X(d_1)/\eta)\varepsilon_Z < p_{\mathrm{th}}^{\mathrm{out}}$ places level 1 strictly below the outer isotropic threshold $p_{\mathrm{th}}^{\mathrm{out}}$, after which the standard concatenated threshold recursion yields doubly exponential error suppression.

## Depends on

- [Logical error rate, bit-flip floor, and optimal distance of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Concatenated quantum code](../fault-tolerance-and-threshold/concatenated-quantum-code.md)
- [Error recursion for concatenated fault-tolerant codes](../error-recursion-for-concatenated-fault-tolerant-codes.md)
- [The threshold theorem](../fault-tolerance-and-threshold/threshold-theorem.md)

## Proof depends on

- [Logical error rate, bit-flip floor, and optimal distance of the repetition-cat code](logical-error-rate-and-bit-flip-floor-of-repetition-cat-code.md)
- [Error recursion for concatenated fault-tolerant codes](../error-recursion-for-concatenated-fault-tolerant-codes.md)
- [The threshold theorem](../fault-tolerance-and-threshold/threshold-theorem.md)

## Sources

- P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*, Phys. Rev. A 78 (2008), 052331, Sections III–V. [https://doi.org/10.1103/PhysRevA.78.052331](https://doi.org/10.1103/PhysRevA.78.052331)
