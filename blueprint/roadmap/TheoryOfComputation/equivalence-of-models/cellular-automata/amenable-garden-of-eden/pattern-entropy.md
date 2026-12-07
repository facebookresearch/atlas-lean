# Pattern entropy along a Følner sequence

Let $G$ be a countable group, $A$ a finite nonempty alphabet, $\mathcal F=(F_n)$ a [right Følner sequence](../../../../GroupTheory/geometric-group-theory/amenable-groups/right-folner-sequences.md), and $\varnothing\ne X\subseteq A^G$. For finite $E\subseteq G$, write $X_E=\{x|_E:x\in X\}$. The **pattern entropy along $\mathcal F$** is

$$
h_{\mathcal F}(X)=\limsup_{n\to\infty}\frac{\log |X_{F_n}|}{|F_n|},
$$

where $\log$ is the natural logarithm. The entropy satisfies $h_{\mathcal F}(X)\le\log|A|$.

The set $X$ need not be closed or shift-invariant. The fixed sequence $\mathcal F$ is part of the definition.

## Expansion

Statement prerequisites:

- [Configurations and translation shifts](../group-foundations/group-configurations.md)
- [Right Følner sequences](../../../../GroupTheory/geometric-group-theory/amenable-groups/right-folner-sequences.md)

Proof prerequisites:

None; this page defines the quantity and records the entropy upper bound.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, equation (5.12) and the entropy bound immediately following it.
