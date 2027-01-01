# Universality of the chase for inclusion dependencies

Let $S$ be a finite set of atoms, $\Sigma$ a set of inclusion dependencies and $S'$ a possibly infinite set of atoms, over
a nonempty set of values, that satisfies $\Sigma$. If a map $g$ of the terms of $S$ sends every atom of $S$ to an atom of
$S'$, then $g$ extends to a map of all terms of the [chase](the-chase-for-inclusion-dependencies.md) that sends every
atom of the result of every finite chase sequence and of every infinite chase sequence of $S$ under $\Sigma$ to an atom
of $S'$. In particular, if there is a
[homomorphism](../../conjunctive-queries-and-join-processing/conjunctive-queries/cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md)
$(S, \bar u) \to (S', \bar v)$, then $(\mathrm{Chase}(S, \Sigma), \bar u) \to (S', \bar v)$.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community/blob/fa6210bfde63ec9408aebd2dd95c2e35af4edb40/pdm-public.pdf>, Lemma 11.8 (p. 81).
