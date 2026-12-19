# Locally complete abstract interpretation

An abstract transfer function $f^\#$ is *locally complete* on a concrete input $c$ if abstracting the concrete post-image of $c$ equals applying the abstract transformer to the abstraction of $c$: no false alarm is introduced by the abstraction at that particular input, even when global completeness fails.

Let $(C, \sqsubseteq) \underset{\alpha}{\overset{\gamma}{\leftrightarrows}} (A, \sqsubseteq_A)$ be a Galois connection between a concrete collecting lattice $C$ and an abstract domain $A$, and let $f : C \to C$ be a monotone concrete semantic transformer with sound abstract counterpart $f^\# : A \to A$ (satisfying $\alpha(f(c)) \sqsubseteq_A f^\#(\alpha(c))$ for all $c \in C$). The pair $(f, f^\#)$ is *locally complete at $c \in C$*, written $\mathbb{C}^A_c(f)$, if

$$\alpha(f(c)) = f^\#(\alpha(c)) \qquad \text{(equivalently, } \alpha(f(\gamma(\alpha(c)))) = \alpha(f(c)) \text{ for the best transformer } f^\# = \alpha \circ f \circ \gamma\text{)}.$$

Whereas *global completeness* demands $\alpha \circ f \circ \gamma = \alpha \circ f$ on all inputs—an unattainable condition for expressive abstract domains—local completeness holds selectively on the actual inputs traversed during analysis and composes along program paths under a proof system (**LCL**) that simultaneously certifies over-approximation and under-approximation.

## Depends on

- [Sound, optimal and complete abstractions](../../../programming-language-semantics/static-analysis/sound-optimal-and-complete-abstractions/sound-optimal-and-complete-abstractions.md)

## Proof depends on

None.

## Sources

- R. Bruni, R. Giacobazzi, R. Gori and F. Ranzato, "A Logic for Locally Complete Abstract Interpretations", *Proceedings of LICS 2021*, IEEE, 2021, pp. 1–13, [DOI 10.1109/LICS52264.2021.9470608](https://doi.org/10.1109/LICS52264.2021.9470608), Section 3.
- R. Bruni, R. Giacobazzi, R. Gori and F. Ranzato, "Correctness and Incorrectness Program Logics from Abstract Interpretation", *Journal of the ACM* 70(2), 2023, Article 15, [DOI 10.1145/3582267](https://doi.org/10.1145/3582267), Section 3.
