# Existence of an SRB measure is undecidable in the Hénon family

Fix a sufficiently small $b_0 > 0$. For $(a,b) \in (0,2] \times (-b_0,b_0)$ let $H_{a,b} : \mathbb R^2 \to \mathbb R^2$ be the Hénon map

$$
H_{a,b}(x,y) = (1-a x^2+y,bx).
$$

In this family a Sinai–Ruelle–Bowen (SRB) measure is an $H_{a,b}$-invariant probability measure $\mu$ with a positive Lyapunov exponent at $\mu$-almost every point and with conditional measures on unstable manifolds absolutely continuous with respect to the induced Lebesgue measure. Let $\mathrm{srb}(H)$ consist of the pairs in this parameter range for which $H_{a,b}$ has an SRB measure.

**Theorem A (Hénon SRB clause).** Arbieto and Matheus state that $\mathrm{srb}(H)$ is undecidable over $\mathbb R$: it and its complement in $\mathbb R^2$ cannot both be halting sets of Blum–Shub–Smale machines with real constants.

## Depends on

- [Lebesgue measure on the real line](../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-the-real-line/lebesgue-measure.md)
- [Blum-Shub-Smale machines and their halting problems](../../../TheoryOfComputation/computability/blum-shub-smale-machines-and-real-halting-problems/blum-shub-smale-machines-their-halting-problems.md)
- [Halting domain of a Blum–Shub–Smale machine](../../../TheoryOfComputation/computability/blum-shub-smale-machine-execution/halting-domain.md)

## Proof depends on

- [Existence of an SRB measure is undecidable in the quadratic family](srb-measure-quadratic.md)
- [Real intervals are Blum–Shub–Smale decidable](real-intervals-are-decidable.md)

## Expansion

The required comparison for $a \in (0,2]$ is $(a,0) \in \mathrm{srb}(H) \iff a \in \mathrm{srb}(Q)$, where $\mathrm{srb}(Q)$ is the SRB parameter set for $Q_a(x)=1-a x^2$. Both directions need justification under the SRB convention for the degenerate map at $b=0$.

## Sources

- A. Arbieto and C. Matheus, "Decidability of chaos for some families of dynamical systems", Foundations of Computational Mathematics 4 (2004), no. 3, https://doi.org/10.1007/s10208-003-0085-y; read in arXiv:math/0212101v2 (Theorem A in the introduction, the definitions and Proposition 2.5 in Section 2, and the proof of Theorem A in Section 3 of arXiv:math/0212101v2).
