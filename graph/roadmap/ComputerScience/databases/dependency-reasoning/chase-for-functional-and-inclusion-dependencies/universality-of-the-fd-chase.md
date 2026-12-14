# Universality of the chase for functional dependencies

Let $S$ be a finite set of atoms, $\Sigma$ a set of [functional dependencies](../../functional-dependencies/fd.md) on its
schema, and take a successful [chase sequence](the-chase-for-functional-dependencies-on-sets-of-atoms.md) of $S$ by
$\Sigma$, with final set of atoms $\mathrm{Chase}(S, \Sigma)$ and chase homomorphism $h_{S, \Sigma}$. Let $S'$ be a set of
atoms that [satisfies](../../functional-dependencies/holds-in.md) $\Sigma$, read as a database by treating its variables
as constants. If a map $g$ of terms sends every atom of $S$ to an atom of $S'$ and a tuple $\bar u$ to $\bar v$, then $g$
sends every atom of $\mathrm{Chase}(S, \Sigma)$ to an atom of $S'$ and $h_{S, \Sigma}(\bar u)$ to $\bar v$. In particular,
if there is a [homomorphism](../../conjunctive-queries/cores-and-minimization/containment-equivalence-and-homomorphisms-of-conjunctive-queries.md)
$(S, \bar u) \to (S', \bar v)$, then

$$\bigl(\mathrm{Chase}(S, \Sigma), h_{S, \Sigma}(\bar u)\bigr) \to (S', \bar v).$$

So the chase result maps homomorphically to every set of atoms that satisfies $\Sigma$ and receives a homomorphism from
$S$. The tableau version for functional and join dependencies is the [tableau chase](../../dependencies-and-the-chase/chasing-tableau-queries-with-functional-and-join-dependencie.md).

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Lemma 10.11 (p. 74), and its use in Proposition 10.13 (p. 75).
