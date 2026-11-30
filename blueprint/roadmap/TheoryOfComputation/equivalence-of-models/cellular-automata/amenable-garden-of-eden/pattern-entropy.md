# Pattern entropy along a Følner sequence

Let $G$ be a countable group, $A$ a finite nonempty alphabet, $\mathcal F=(F_n)$ a [right Følner sequence](right-folner-sequences.md), and $\varnothing\ne X\subseteq A^G$. For finite $E\subseteq G$, write $X_E=\{x|_E:x\in X\}$. The **pattern entropy along $\mathcal F$** is

$$
h_{\mathcal F}(X)=\limsup_{n\to\infty}\frac{\log |X_{F_n}|}{|F_n|},
$$

where $\log$ is the natural logarithm. Since $1\le |X_{F_n}|\le |A|^{|F_n|}$, this is a real number between $0$ and $\log|A|$.

No closedness or shift invariance is required of $X$. The fixed sequence is part of this definition; no assertion of sequence-independence or existence of a true limit is needed here. The empty set is excluded, so there is no convention for $\log0$ hidden in the definition. This is a pattern-counting quantity, not measure-theoretic entropy of an unspecified probability measure.

## Depends on

- [Configurations on groups](../group-foundations/group-configurations.md)
- [Finite patterns](../group-foundations/finite-patterns-and-cylinders.md)
- [Right Følner sequences](right-folner-sequences.md)

## Proof depends on

None; this page defines the quantity and records its immediate counting bounds.

## Sources

- T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, equation (5.12) and Remark 5.9. The nonempty-set restriction makes all logarithms in this development ordinary real logarithms.
