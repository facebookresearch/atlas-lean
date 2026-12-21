# Chase homomorphism of a successful functional-dependency chase sequence

Fix a [relational schema](../../dependencies-and-the-chase/relational-schema.md) $\mathbf{S}$, arbitrary sets $C$ of constants and $V$ of variables with a strict total order $<$ on $V$, a finite atom set $I$ over $\mathbf{S}$ with terms in $C \sqcup V$, and a family $\Sigma$ assigning to each relation name $R$ a set $\Sigma_R$ of [functional dependencies](../../functional-dependencies/fd.md) on $\mathrm{Attr}(R)$, as in [the chase for functional dependencies on sets of atoms](the-chase-for-functional-dependencies-on-sets-of-atoms.md).

Let $s$ be a successful [chase sequence](the-chase-for-functional-dependencies-on-sets-of-atoms.md) of $I$ under $\Sigma$ with final finite atom set $J$, and let $(p_1, \dots, p_n)$ ($n \ge 0$) be its finite list of non-failing variable replacements in execution order. The **chase homomorphism** $h_s : C \sqcup V \to C \sqcup V$ of $s$ is defined recursively on that list by right fold:

- for the empty list ($n = 0$), $h_s$ is the identity map $\mathrm{id}_{C \sqcup V}$;
- for a list obtained by prepending $p$ to a list $L$, $h_s = h_L \circ \rho_p$, where $h_L$ is the fold over $L$ and $\rho_p$ is the replacement map of $p$.

Equivalently, for $(p_1, \dots, p_n)$ with $n \ge 1$, $h_s = \rho_{p_n} \circ \dots \circ \rho_{p_1}$, applying the first replacement $p_1$ first and the last replacement $p_n$ last. The map acts on all tagged terms in $C \sqcup V$, not only on terms occurring in $I$.

## Remarks

For the image identity $h_s(I) = J$, see [image of a successful chase homomorphism](../map-hom.md). For image equality across distinct successful chase sequences, see [termination and uniqueness](the-fd-chase-terminates-with-a-unique-result.md). For the notation $h_{S, \Sigma}$ choosing a fixed successful sequence when the outcome is unique and non-failing, see [chase homomorphism of the functional-dependency chase](chase-homomorphism-of-the-fd-chase.md).

The source's claims beyond the statement above. In Arenas et al. (p. 73), the chase homomorphism $h_s$ is defined on the domain of the starting atom set by composing the multi-attribute step maps along $s$, rather than on all of $C \sqcup V$. The cited edition of Arenas et al. is a preliminary open-access textbook version.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, definition of the chase homomorphism $h_s$ (p. 73).
