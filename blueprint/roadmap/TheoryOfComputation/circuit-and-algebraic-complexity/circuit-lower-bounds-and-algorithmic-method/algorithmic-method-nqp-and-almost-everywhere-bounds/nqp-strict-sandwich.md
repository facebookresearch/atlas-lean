# NP ⊆ NQP ⊆ NEXP, with both inclusions strict

Nondeterministic quasi-polynomial time lies strictly between nondeterministic polynomial and nondeterministic exponential time:

$$
\mathrm{NP} \subsetneq \mathrm{NQP} \subsetneq \mathrm{NEXP}.
$$

The inclusions compare time bounds, once NP is identified with $\mathrm{NTIME}[n^{O(1)}]$: $n^{c} = 2^{c \log n}$ and $2^{C \log^{k} n} \le 2^{C n^{k}}$. The separations follow from the nondeterministic time hierarchy theorem in its general form for time-constructible bounds.

## Depends on

- [Nondeterministic quasi-polynomial time](nqp-class.md)
- [The complexity class NP](../../../structural-complexity/time-and-space-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class NEXP](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-04/nexp.md)

## Proof depends on

- [Nondeterministic time hierarchy](../../../structural-complexity/hierarchy-theorems-and-barriers/time-hierarchy-theorem/nondet-time-hierarchy.md): only its general form for time-constructible bounds gives the two separations; the case $\mathrm{NTIME}(n^{2}) \not\subseteq \mathrm{NTIME}(n)$ gives neither.
- [Nondeterministic time classes](../../../structural-complexity/time-and-space-classes/time-and-space-complexity-classes/part-05/ntime.md): $\mathrm{NP} \subseteq \mathrm{NQP}$ also needs NP, defined by polynomial-time verifiers, to lie in $\mathrm{NTIME}[n^{O(1)}]$.

## Sources

- C. Murray, R. Williams, "Circuit lower bounds for nondeterministic quasi-polytime: an easy witness lemma for NP and NQP", STOC (2018); SIAM Journal on Computing 49 (2020): the abstract and Section 1 for $\mathrm{NQP}$; Section 5 takes its hard languages from the nondeterministic time hierarchy of Seiferas, Fischer and Meyer and of Žák.
- J. I. Seiferas, M. J. Fischer and A. R. Meyer, "Separating nondeterministic time complexity classes", *Journal of the ACM* 25 (1978), 146–167.
- S. Žák, "A Turing machine time hierarchy", *Theoretical Computer Science* 26 (1983), 327–333.
