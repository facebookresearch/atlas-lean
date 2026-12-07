# Bellman–Åström Markov parameters of linear compartmental models

The Markov parameters of a controlled linear time-invariant compartmental system are the successive time derivatives of its impulse response at $t = 0$, equivalently the coefficients of the transfer-matrix Laurent expansion at infinity.

**Definition.** For an $n$-compartment continuous-time linear time-invariant (LTI) state-space structure $(A(\theta), B(\theta), C(\theta))$ with $A(\theta) \in \mathbb{R}^{n \times n}$, $B(\theta) \in \mathbb{R}^{n \times m}$, $C(\theta) \in \mathbb{R}^{k \times n}$, and zero initial state $x(0) = 0$ (as in [LTI transfer-function structural identifiability](../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md)), the **$r$-th Markov parameter** ($r \in \mathbb{N}$) is the $k \times m$ matrix

$$M_r(\theta) = C(\theta)\,A(\theta)^r\,B(\theta).$$

Expanding the impulse-response matrix $H(t; \theta) = C(\theta) e^{t A(\theta)} B(\theta)$ and the transfer matrix $W(s; \theta) = C(\theta)(s I_n - A(\theta))^{-1} B(\theta)$ (for $|s| > \|A(\theta)\|$) yields

$$H(t; \theta) = \sum_{r=0}^\infty M_r(\theta)\,\frac{t^r}{r!}, \qquad W(s; \theta) = \sum_{r=0}^\infty M_r(\theta)\,s^{-(r+1)},$$

identifying $M_r(\theta) = H^{(r)}(0; \theta)$ as the time derivatives at $0$ and the Laurent coefficients at infinity.

## Depends on

- [Structural identifiability of LTI state-space structures from transfer-function invariants](../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md)

## Proof depends on

None.

## Sources

- R. Bellman and K. J. Åström, "On structural identifiability", *Mathematical Biosciences* 7(3–4) (1970), 329–339, Section 2 (Markov parameters $C A^r B$), <https://doi.org/10.1016/0025-5564(70)90132-X>.
- C. Cobelli and J. J. DiStefano III, "Parameter and structural identifiability concepts and ambiguities: a critical review and analysis", *American Journal of Physiology-Regulatory, Integrative and Comparative Physiology* 239(1) (1980), R7–R24, <https://doi.org/10.1152/ajpregu.1980.239.1.R7>.
