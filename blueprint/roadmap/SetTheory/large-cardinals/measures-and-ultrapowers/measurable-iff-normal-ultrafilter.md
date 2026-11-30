# A cardinal is measurable if and only if it carries a normal ultrafilter

An uncountable cardinal $\kappa$ is [measurable](../measurable-cardinal.md) if and only if there is a [normal](normal-ultrafilter.md), nonprincipal, $\kappa$-complete ultrafilter on $\kappa$.

Koepke's proof starts from a nonprincipal $\kappa$-complete ultrafilter $U$ on $\kappa$. The relation $f <_U g$, defined by $\{i < \kappa : f(i) < g(i)\} \in U$, is well-founded on the functions from $\kappa$ to $\kappa$, by $\kappa$-completeness. A function $f$ of $<_U$-rank exactly $\kappa$ exists, and $\tilde U = \{X \subseteq \kappa : f^{-1}(X) \in U\}$ is the required normal ultrafilter: a function regressive on a set in $\tilde U$ composes with $f$ to a function of smaller rank, which is constant on a set in $U$.

## Depends on

- [Measurable cardinal](../measurable-cardinal.md)
- [Normal ultrafilter](normal-ultrafilter.md)

## Sources

- P. Koepke, *Set Theory*, lecture notes, University of Bonn, winter semester 2018/19, <https://www.math.uni-bonn.de/ag/logik/teaching/2018WS/set_theory/current_scriptum.pdf>: Section 21, Lemma 170, Definition 171, Lemmas 172 and 174, Definition 175 and Theorem 176, with the proof of the claims (1)–(4) before it.
