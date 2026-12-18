# Embedded multivalued dependencies as template dependencies

Let $[X, Y]$ be an [embedded multivalued dependency](embedded-multivalued-dependency.md) over a finite universe $U$.
Choose tuples $t_1, t_2$ over $U$ that agree on $X \cap Y$ and whose other entries are pairwise distinct values,
also distinct from the shared entries, and a tuple $w$ with $w[X] = t_1[X]$, $w[Y] = t_2[Y]$ and, on
$U \setminus (X \cup Y)$, pairwise distinct values that occur neither in $t_1$ nor in $t_2$. Then a relation over $U$ satisfies
$[X, Y]$ if and only if it satisfies the [template dependency](template-dependency.md)
$\langle w, \{t_1, t_2\} \rangle$, which is typed when $U$ is typed. With value sets coded by natural numbers, the
template dependency is computable from $[X, Y]$.

## Depends on

- [Embedded multivalued dependency](embedded-multivalued-dependency.md)
- [Template and equality-generating dependencies](template-dependency.md)

## Sources

- M. Y. Vardi, *The implication and finite implication problems for typed template dependencies*, J. Comput. System Sci. 28 (1984) 3–28; author's copy <https://www.cs.rice.edu/~vardi/papers/pods82rj.pdf>, p. 4 (the class of template dependencies contains the embedded multivalued dependencies).
- S. Abiteboul, R. Hull and V. Vianu, *Foundations of Databases*, Addison-Wesley, 1995; authors' web edition <https://webdam.di.ens.fr/Alice/pdfs/all.pdf>, p. 218 (embedded multivalued dependencies are typed dependencies) and p. 233 (template dependencies are the typed single-head tuple-generating dependencies).
- C. Herrmann, *Corrigendum to "On the undecidability of implications between embedded multivalued database dependencies"*, Inform. and Comput. 204 (2006) 1847–1851, doi:10.1016/j.ic.2006.09.002; author's copy <https://www2.mathematik.tu-darmstadt.de/~herrmann/coremvd.pdf>, p. 1848 (satisfaction of $[X, Y]$).
