# The result of the chase for functional dependencies satisfies them

Let $S$ be a finite set of atoms and $\Sigma$ a set of [functional dependencies](../../functional-dependencies/fd.md)
on its schema. The final set of atoms of every successful
[chase sequence](the-chase-for-functional-dependencies-on-sets-of-atoms.md) of $S$ by $\Sigma$
[satisfies](../../functional-dependencies/holds-in.md) $\Sigma$, read as a database by treating its variables as
constants. In particular, when all completed chase sequences have the same outcome $\mathrm{Chase}(S, \Sigma)$ and
$\mathrm{Chase}(S, \Sigma) \ne \bot$, then $\mathrm{Chase}(S, \Sigma)$ satisfies $\Sigma$.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Lemma 10.8 (p. 73).
- The form for every successful chase sequence and an arbitrary set of functional dependencies is derived here.
