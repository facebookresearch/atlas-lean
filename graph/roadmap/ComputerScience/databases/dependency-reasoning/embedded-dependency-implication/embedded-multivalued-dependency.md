# Embedded multivalued dependency

Work over a finite universe $U$ of attributes, each with its own infinite domain, with tuples and relations over $U$ as
on the page on [template dependencies](template-dependency.md); $t[X]$ is the restriction of a tuple $t$ to
$X \subseteq U$. An *embedded multivalued dependency* (EMVD) over $U$ is a pair of attribute sets $X, Y \subseteq U$,
written $[X, Y]$. A relation $I$ over $U$ satisfies $[X, Y]$ when for all $t_1, t_2 \in I$ with
$t_1[X \cap Y] = t_2[X \cap Y]$ there is $t \in I$ with $t[X] = t_1[X]$ and $t[Y] = t_2[Y]$; here $X \cap Y$ may be
empty, and then the condition applies to all pairs $t_1, t_2 \in I$. A finite set $\Sigma$ of EMVDs over $U$ implies an
EMVD $\sigma$ over $U$ when every relation over $U$ that satisfies each member of $\Sigma$ satisfies $\sigma$, and
finitely implies it when every finite such relation satisfies $\sigma$.

## Depends on

- [Template and equality-generating dependencies](template-dependency.md)

## Sources

- C. Herrmann, *Corrigendum to "On the undecidability of implications between embedded multivalued database dependencies"*, Inform. and Comput. 204 (2006) 1847–1851, doi:10.1016/j.ic.2006.09.002; author's copy <https://www2.mathematik.tu-darmstadt.de/~herrmann/coremvd.pdf>, p. 1847 (implications and the finite implication problem) and p. 1848 (notation $[X, Y]$ and its satisfaction in a relation over $U$, in the model of Beeri and Vardi).
- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, Sections 2.1–2.3 (pp. 5–6: attributes, domains, tuples, relations and implication).
