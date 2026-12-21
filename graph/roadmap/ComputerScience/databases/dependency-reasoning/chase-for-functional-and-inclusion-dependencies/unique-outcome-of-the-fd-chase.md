# Unique outcome of the functional-dependency chase

Fix a [relational schema](../../dependencies-and-the-chase/relational-schema.md) $\mathbf{S}$, arbitrary sets $C$ of constants and $V$ of variables with a strict total order $<$ on $V$, a finite atom set $I$ over $\mathbf{S}$ with terms in $C \sqcup V$, and a family $\Sigma$ assigning to each relation name $R$ a set $\Sigma_R$ of [functional dependencies](../../functional-dependencies/fd.md) on $\mathrm{Attr}(R)$, as in [the chase for functional dependencies on sets of atoms](the-chase-for-functional-dependencies-on-sets-of-atoms.md).

Assume there exists a unique outcome $o$ (either failure $\bot$ or a finite atom set $J$) such that at least one completed [chase sequence](the-chase-for-functional-dependencies-on-sets-of-atoms.md) of $I$ under $\Sigma$ has outcome $o$. The **unique outcome of the functional-dependency chase**, written $\mathrm{Chase}(I, \Sigma)$ (or $\mathrm{Chase}(S, \Sigma)$ for an atom set $S$), is that unique outcome $o$ selected from this uniqueness witness (by classical choice). It is either failure $\bot$ or a finite atom set $J$.

This definition takes existence and uniqueness of the completed outcome as a hypothesis; it does not assert that a unique outcome exists, nor does it select a chase homomorphism.

## Remarks

For the theorem that every completed chase sequence has outcome equal to $\mathrm{Chase}(I, \Sigma)$, see [the unique chase result agrees with every completed sequence](../result-eq-outcome.md). For termination and uniqueness of the outcome, see [termination and uniqueness](the-fd-chase-terminates-with-a-unique-result.md). For the chase homomorphism $h_{S, \Sigma}$ of a fixed successful sequence when $\mathrm{Chase}(S, \Sigma) \ne \bot$, see [chase homomorphism of the functional-dependency chase](chase-homomorphism-of-the-fd-chase.md).

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, paragraph after Lemma 10.7 (p. 73).
