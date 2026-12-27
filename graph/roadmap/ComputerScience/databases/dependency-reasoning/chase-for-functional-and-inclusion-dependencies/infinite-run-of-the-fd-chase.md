# Infinite run of the functional-dependency chase

Fix a [relational schema](../../dependencies-and-the-chase/relational-schema.md) $\mathbf{S}$, arbitrary sets $C$ of constants and $V$ of variables with a strict total order $<$ on $V$ (with no order on $C$ and no decidability or complexity condition on $<$), a finite atom set $I$ over $\mathbf{S}$ with terms in $C \sqcup V$, and a family $\Sigma$ assigning to each relation name $R$ a set $\Sigma_R$ of [functional dependencies](../../functional-dependencies/fd.md) on $\mathrm{Attr}(R)$, with chase steps and replacement maps as in [the chase for functional dependencies on sets of atoms](the-chase-for-functional-dependencies-on-sets-of-atoms.md).

Let $(S_n)_{n \in \mathbb{N}}$ be an infinite sequence of finite atom sets over $\mathbf{S}$ with terms in $C \sqcup V$, and let $(p_n)_{n \in \mathbb{N}}$ be an infinite sequence of variable replacements $p_n = (x_n, t_n) \in V \times (C \sqcup V)$. The pair $((S_n)_{n \in \mathbb{N}}, (p_n)_{n \in \mathbb{N}})$ is an **infinite run of the functional-dependency chase** from $I$ under $\Sigma$ if:

- $S_0 = I$; and
- for every $n \in \mathbb{N}$, the non-failing replacement $p_n$ is an applicable chase step to $S_n$ under $\Sigma$, and $S_{n+1} = \rho_{p_n}(S_n)$ is the image of $S_n$ under applying the replacement map $\rho_{p_n}$ across all relations of $\mathbf{S}$.

Because every transition applies a non-failing replacement, failure ($\bot$) cannot occur in an infinite run. This predicate specifies candidate infinite runs without asserting that any infinite run exists.

## Remarks

For the applicability clause extracted at an index $n$, see [the chosen replacement is applicable at each index of an infinite run](../step-2.md). For nonexistence of infinite runs, see [termination and uniqueness](the-fd-chase-terminates-with-a-unique-result.md).

The source's claims beyond the statement above. In Arenas et al., Definition 10.5 (second bullet, p. 72), an infinite chase sequence is given as the stream of atom sets $(S_n)_{n \in \mathbb{N}}$ alone, with each $S_{n+1}$ obtained from $S_n$ by an applicable multi-attribute chase step, rather than paired explicitly with the stream of singleton-attribute replacements $(p_n)_{n \in \mathbb{N}}$. The cited edition of Arenas et al. is a preliminary open-access textbook version.

## Sources

- M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory: Querying Data*, preliminary version of 19 August 2022, open access at <https://github.com/pdm-book/community>, Definition 10.5 (second bullet, p. 72).
