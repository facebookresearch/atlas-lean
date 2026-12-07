# A cardinal is $\kappa$-supercompact if and only if it is measurable

An uncountable cardinal $\kappa$ is [measurable](../measurable-cardinal.md) if and only if it is $\kappa$-[supercompact](supercompact-cardinal.md), that is, if and only if there is a [normal fine ultrafilter](normal-fine-ultrafilter.md) on $P_\kappa(\kappa)$. In particular every supercompact cardinal is measurable.

Schlicht proves the equivalence through elementary embeddings. A nonprincipal $\kappa$-complete ultrafilter $U$ on $\kappa$ gives the ultrapower embedding $j_U : V \to M_U$ with critical point $\kappa$, $j_U(\kappa) > \kappa$ and $j_U[\kappa] = \kappa \in M_U$; conversely, for an elementary embedding $j : V \to M$ into a transitive class with critical point $\kappa$ and $j[\kappa] \in M$, the set $\{X \subseteq P_\kappa(\kappa) : j[\kappa] \in j(X)\}$ is a normal fine ultrafilter on $P_\kappa(\kappa)$. Schlicht derives measurability from the existence of such an embedding.

## Depends on

- [Measurable cardinal](../measurable-cardinal.md)
- [Supercompact cardinal](supercompact-cardinal.md)
- [Normal fine ultrafilter on $P_\kappa(\lambda)$](normal-fine-ultrafilter.md)

## Proof depends on

- [Ultrapowers of the universe by measures](../measures-and-ultrapowers/ultrapowers-of-the-universe.md)

## Sources

- P. Schlicht, *Lecture notes: Advanced topics in mathematical logic* (forcing and large cardinals), University of Bonn, summer semester 2016, version of May 4, 2016, <https://www.math.uni-bonn.de/ag/logik/teaching/2016SS/Advanced%20topics/2016%20Lecture%20notes%20on%20forcing.pdf>: §1.1, Lemma 1.1.20 (with $\lambda = \kappa$) and Lemma 1.1.27 with their proofs.
