# Bellman–Åström Markov parameters of linear compartmental models

The Markov parameters of a controlled linear time-invariant compartmental system are the matrices $C(\theta)\,A(\theta)^r\,B(\theta)$.

**Definition.** For an $n$-compartment continuous-time linear time-invariant (LTI) state-space structure $(A(\theta), B(\theta), C(\theta))$ with $A(\theta) \in \mathbb{R}^{n \times n}$, $B(\theta) \in \mathbb{R}^{n \times m}$, $C(\theta) \in \mathbb{R}^{k \times n}$, and zero initial state $x(0) = 0$ (as in [LTI transfer-function structural identifiability](../../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md)), the **$r$-th Markov parameter** ($r \in \mathbb{N}$) is the $k \times m$ matrix

$$M_r(\theta) = C(\theta)\,A(\theta)^r\,B(\theta).$$

Its expansions of the impulse response and the transfer matrix are stated in [Bellman–Åström Markov expansions for compartmental LTI structures](markov-expansions.md).

## Sources

- R. Bellman and K. J. Åström, "On structural identifiability", *Mathematical Biosciences* 7(3–4) (1970), 329–339, Section 2 (Markov parameters $C A^r B$), <https://doi.org/10.1016/0025-5564(70)90132-X>.
- C. Cobelli and J. J. DiStefano III, "Parameter and structural identifiability concepts and ambiguities: a critical review and analysis", *American Journal of Physiology-Regulatory, Integrative and Comparative Physiology* 239(1) (1980), R7–R24, <https://doi.org/10.1152/ajpregu.1980.239.1.R7>.
