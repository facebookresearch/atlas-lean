# Finite Markov-parameter criterion for LTI structural identifiability

Two $n$-dimensional linear time-invariant compartmental systems have identical impulse responses for all time if and only if their first $2n$ Bellman–Åström Markov parameters coincide, reducing global structural identifiability to injectivity of a finite polynomial map.

**Theorem.** Let $(A(\theta), B(\theta), C(\theta))$ be an $n$-dimensional LTI state-space structure over a parameter set $\Theta$, with impulse response $H(t; \theta) = C(\theta) e^{t A(\theta)} B(\theta)$ and [Bellman–Åström Markov parameters](bellman-astrom-markov-parameter-identifiability.md) $M_r(\theta) = C(\theta) A(\theta)^r B(\theta)$.

**1. (Finite $2n$-parameter determinacy.)** For any two parameters $\theta, \theta' \in \Theta$, the impulse responses satisfy $H(t; \theta) = H(t; \theta')$ for all $t \ge 0$ if and only if

$$M_r(\theta) = M_r(\theta') \qquad \text{for every } r = 0, 1, \dots, 2n - 1.$$

**2. (Structural identifiability equivalence.)** The state-space structure is globally structurally identifiable on $\Theta$ from zero-initial-state input–output trajectories if and only if the finite map $\theta \mapsto (M_0(\theta), M_1(\theta), \dots, M_{2n-1}(\theta))$ is injective on $\Theta$.

**Proof sketch.** Necessity is immediate because $M_r(\theta) = H^{(r)}(0; \theta)$. For sufficiency, form the $2n$-dimensional block-diagonal difference system

$$\mathcal{A} = \begin{pmatrix} A(\theta) & 0 \\ 0 & A(\theta') \end{pmatrix}, \qquad \mathcal{B} = \begin{pmatrix} B(\theta) \\ B(\theta') \end{pmatrix}, \qquad \mathcal{C} = \begin{pmatrix} C(\theta) & -C(\theta') \end{pmatrix},$$

so that $\mathcal{C} \mathcal{A}^r \mathcal{B} = M_r(\theta) - M_r(\theta')$ for every $r \ge 0$. By the Cayley–Hamilton theorem applied to the $2n \times 2n$ matrix $\mathcal{A}$, every power $\mathcal{A}^r$ for $r \ge 2n$ is a linear combination of $I_{2n}, \mathcal{A}, \dots, \mathcal{A}^{2n-1}$. Therefore $\mathcal{C} \mathcal{A}^r \mathcal{B} = 0$ for $0 \le r \le 2n - 1$ implies $\mathcal{C} \mathcal{A}^r \mathcal{B} = 0$ for all $r \ge 0$, so

$$H(t; \theta) - H(t; \theta') = \sum_{r=0}^\infty \mathcal{C} \mathcal{A}^r \mathcal{B}\,\frac{t^r}{r!} = 0$$

for all $t \ge 0$, proving (1). Equivalence (2) follows directly from (1) and [LTI transfer-function structural identifiability](../../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md).

## Depends on

- [Bellman–Åström Markov parameters of linear compartmental models](bellman-astrom-markov-parameter-identifiability.md)
- [Structural identifiability of LTI state-space structures from transfer-function invariants](../../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md)

## Proof depends on

- [Bellman–Åström Markov parameters of linear compartmental models](bellman-astrom-markov-parameter-identifiability.md)
- [Structural identifiability of LTI state-space structures from transfer-function invariants](../../../../systems-biology/parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/structural-identifiability-of-lti-state-space-structures-from-transfer-function-invariants.md)

## Sources

- R. Bellman and K. J. Åström, "On structural identifiability", *Mathematical Biosciences* 7(3–4) (1970), 329–339, Section 2 (finite $2n$-Markov-parameter characterization), <https://doi.org/10.1016/0025-5564(70)90132-X>.
- C. Cobelli and J. J. DiStefano III, "Parameter and structural identifiability concepts and ambiguities: a critical review and analysis", *American Journal of Physiology-Regulatory, Integrative and Comparative Physiology* 239(1) (1980), R7–R24, <https://doi.org/10.1152/ajpregu.1980.239.1.R7>.
