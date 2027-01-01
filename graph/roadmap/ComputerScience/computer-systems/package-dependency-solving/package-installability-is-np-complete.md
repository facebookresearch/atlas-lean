# Package installability is NP-complete

Deciding whether a single package can be installed from a repository is already NP-complete as soon as dependencies may offer alternatives and packages may conflict. The reduction encodes a 3-CNF formula: literals become packages, two of which conflict exactly when the literals are complementary, and each clause becomes a package with one dependency, which any literal of the clause can meet.

**Problem.** INSTALLABILITY: given a finite repository $R = (P, D, C)$, listed explicitly, and a package $\pi \in P$, decide whether $\pi$ is installable in $R$.

**Theorem.** INSTALLABILITY is NP-complete.

**Proof.** *Membership in NP.* A certificate is a set $I \subseteq P$ with $\pi \in I$; abundance and peace are checked in time polynomial (indeed linear up to lookups) in the size of $R$.

*NP-hardness.* Reduce 3-SAT. Let $F = C_1 \wedge \cdots \wedge C_n$ over variables $x_1, \ldots, x_r$, where each clause $C_i$ is a disjunction of at most three literals. Build $R_F$ with all packages at version $0$ and distinct units:

- for each literal $L$ occurring in $F$, a package $p_L$ with no dependencies, conflicting with $p_{\bar L}$ when the complementary literal $\bar L$ also occurs;
- for each clause $C_i$, a package $c_i$ with the single dependency $D(c_i) = \{\{p_L : L \text{ occurs in } C_i\}\}$; for an empty clause this is $\{\emptyset\}$, and $c_i$ cannot be installed;
- a package $f$ with $D(f) = \{\{c_1\}, \ldots, \{c_n\}\}$.

$R_F$ has size linear in $F$. If an assignment $\alpha$ satisfies $F$, then

$$
I = \{f, c_1, \ldots, c_n\} \cup \{p_L : L \text{ occurs in } F \text{ and } \alpha \text{ makes } L \text{ true}\}
$$

is healthy and contains $f$: each $C_i$ has a true literal, and no literal and its complement are both true. Conversely, let $I$ be healthy with $f \in I$. Abundance puts every $c_i$ in $I$ and, for each $i$, some $p_L$ with $L$ in $C_i$; peace forbids $p_L$ and $p_{\bar L}$ together. Define $\alpha(x) = \mathrm{true}$ iff $p_x \in I$. If $p_{\neg x} \in I$ then $p_x \notin I$, so $\neg x$ is true; thus every literal whose package lies in $I$ is true under $\alpha$, and every clause is satisfied. Hence $f$ is installable in $R_F$ iff $F$ is satisfiable. $\square$

**Remark.** The reduction uses one version per unit, so the same-unit conflicts of the repository model play no role; it uses both disjunctive dependencies and conflicts, and dropping either makes the problem polynomial.

## Depends on

- [Package repositories, healthy installations and installability](healthy-installation-and-installability.md)
- [NP-complete decision problems](../../../TheoryOfComputation/complexity-classes/mahaney-s-theorem/npcomplete.md)

## Proof depends on

- [3SAT is NP-hard](../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/sat3-dec-np-hard.md)
- [Package repositories, healthy installations and installability](healthy-installation-and-installability.md)

## Sources

- Pietro Abate, Roberto Di Cosmo, Ralf Treinen and Stefano Zacchiroli, "Dependency solving: A separate concern in component evolution management", *Journal of Systems and Software* 85(10):2228–2240, 2012, [source text](https://doi.org/10.1016/j.jss.2012.02.018); read in the authors' version reprinted in Stefano Zacchiroli, *Large-scale Modeling, Analysis, and Preservation of Free and Open Source Software*, Habilitation à diriger des recherches, Université Paris Diderot, defended 27 November 2017, [source text](http://upsilon.cc/zack/research/publications/hdr-thesis.pdf): Section 2.1, Theorem 1 (satisfiability of package upgrade requests is NP-complete when the component model features conflicts and disjunctive dependencies) and its proof by reduction from 3-SAT with literal, clause and formula packages, in the special case of a single install request on an empty installation (reprint p. 5, thesis PDF p. 154). The theorem statement there credits an earlier proof, in a more special setting, to the EDOS project report cited in the paper.
- Fabio Mancinelli, Jaap Boender, Roberto Di Cosmo, Jérôme Vouillon, Berke Durak, Xavier Leroy and Ralf Treinen, "Managing the Complexity of Large Free and Open Source Package-Based Software Distributions", in *Proceedings of the 21st IEEE/ACM International Conference on Automated Software Engineering (ASE 2006)*, pp. 199–208, [source text](https://doi.org/10.1109/ASE.2006.49); authors' copy [source text](https://xavierleroy.org/publi/edos-ase06.pdf): Definitions 2–4 (the repository, healthy installation and installability notions used in the problem statement), pp. 202–203; Section 3.1 (the encoding of installability as Boolean satisfiability), p. 204.
