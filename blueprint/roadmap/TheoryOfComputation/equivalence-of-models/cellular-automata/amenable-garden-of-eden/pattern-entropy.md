# Pattern entropy along a Følner sequence

For any sequence $\mathcal F=(F_n)$ of finite windows in a group $G$ and any set $X\subseteq A^G$ of configurations, write $X_E=\{x|_E:x\in X\}$ for finite $E\subseteq G$. The **pattern entropy along $\mathcal F$** is the real limsup

$$
h_{\mathcal F}(X)=\limsup_{n\to\infty}\frac{\log |X_{F_n}|}{|F_n|},
$$

with the natural logarithm, where $|X_{F_n}|$ is taken to be $0$ for an infinite pattern set, $\log 0 = 0$, and division by zero gives zero. For a finite nonempty alphabet $A$, nonempty $X$, and a fixed [right Følner sequence](../../../../GroupTheory/geometric-group-theory/amenable-groups/right-folner-sequences.md) $\mathcal F$, this is the pattern entropy along $\mathcal F$. See the [pattern entropy upper bound](folner-pattern-entropy-le-log-card.md).

## Expansion

Statement prerequisites:

- [Configurations and translation shifts](../group-foundations/group-configurations.md)
- [Right Følner sequences](../../../../GroupTheory/geometric-group-theory/amenable-groups/right-folner-sequences.md)

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, equation (5.12) and the entropy bound immediately following it.
