# Package repositories, healthy installations and installability

Package-based software distributions describe each package by its dependencies, possibly with alternatives, and its conflicts. Mancinelli and coauthors abstract this metadata into a repository with a dependency function and a conflict relation; a package is installable when some set of packages containing it has every dependency met and no conflict inside.

**Definition (repository).** A package is a pair $(u, v)$ of a unit name and a version. A *repository* is a triple $R = (P, D, C)$ where $P$ is a set of packages, $D : P \to \mathcal{P}(\mathcal{P}(P))$ is the *dependency function* and $C \subseteq P \times P$ is the *conflict relation*, such that $C$ is symmetric and any two packages with the same unit and different versions conflict. Each $D(\pi) = \{d_1, \ldots, d_k\}$ is read as the conjunction of the disjunctions $d_i$: every $d_i$ must be met by at least one of its packages. In particular $\emptyset \in D(\pi)$ makes $\pi$ uninstallable.

**Definition (installation).** An *installation* of $R$ is a subset $I \subseteq P$. It is *healthy* when

- (abundance) for every $\pi \in I$ and every $d \in D(\pi)$, $I \cap d \neq \emptyset$; and
- (peace) $(I \times I) \cap C = \emptyset$.

**Definition (installability).** A package $\pi$ is *installable* in $R$ when some healthy installation contains $\pi$; a set $\Pi \subseteq P$ is *co-installable* when some healthy installation contains $\Pi$.

**Boundary cases.** Distinguish $D(\pi)=\emptyset$ (no dependency clauses to check) from $D(\pi)=\{\emptyset\}$ (one clause that no installation can satisfy). A cycle is not itself a reason to reject a package: if $a$ requires $b$, $b$ requires $a$, and there are no conflicts, $\{a,b\}$ is healthy. The definition asks for a simultaneous installation, not for an installation order.

**Example.** Let $D(a) = \{\{b\}, \{c, d\}, \{d, e\}, \{d, f\}\}$, $D(b) = \{\{g\}\}$, $D(c) = \{\{g, h, i\}\}$, $D(d) = \{\{h, i\}\}$, $D(e) = D(f) = \{\{j\}\}$, other packages without dependencies, and conflicts $c$–$e$, $e$–$i$, $g$–$h$ (all packages distinct units). Then $\{a, b, d, g, i\}$ is healthy, so $a$ is installable. Installable packages need not be co-installable: if $a$ depends on $c$, $b$ on $d$, and $c$ conflicts with $d$, then $a$ and $b$ are each installable but $\{a, b\}$ is not co-installable.

**Proposition (subrepositories suffice).** The *dependency closure* $\Delta(\Pi)$ is the least superset of $\Pi$ containing every member of every $d \in D(\rho)$ for each $\rho$ in it. Let $R|_\pi$ be the repository with packages $\Delta(\{\pi\})$ and $D$, $C$ restricted to them. Then $\pi$ is installable in $R$ if and only if it is installable in $R|_\pi$. Indeed, if $I$ is healthy in $R$ then $I \cap \Delta(\{\pi\})$ is healthy in $R|_\pi$, since every dependency of a package in the closure lies inside the closure; conversely a healthy installation of $R|_\pi$ is healthy in $R$, as dependencies and conflicts of its packages are unchanged.

## Depends on

None.

## Proof depends on

None.

## Sources

- Fabio Mancinelli, Jaap Boender, Roberto Di Cosmo, Jérôme Vouillon, Berke Durak, Xavier Leroy and Ralf Treinen, "Managing the Complexity of Large Free and Open Source Package-Based Software Distributions", in *Proceedings of the 21st IEEE/ACM International Conference on Automated Software Engineering (ASE 2006)*, pp. 199–208, [source text](https://doi.org/10.1109/ASE.2006.49); authors' copy [source text](https://xavierleroy.org/publi/edos-ase06.pdf): Section 3, Definition 2 (Repository), Definition 3 (Installation; abundance and peace), Definition 4 (Installability and co-installability), Example 1 and Example 2, pp. 202–203; Definition 5 (Dependency closure), Definition 6 (Generated subrepository) and Proposition 1 (Completeness of subrepositories), pp. 203–204.
- Pietro Abate, Roberto Di Cosmo, Ralf Treinen and Stefano Zacchiroli, "Dependency solving: A separate concern in component evolution management", *Journal of Systems and Software* 85(10):2228–2240, 2012, [source text](https://doi.org/10.1016/j.jss.2012.02.018); read in the authors' version reprinted in Stefano Zacchiroli, *Large-scale Modeling, Analysis, and Preservation of Free and Open Source Software*, Habilitation à diriger des recherches, Université Paris Diderot, defended 27 November 2017, [source text](http://upsilon.cc/zack/research/publications/hdr-thesis.pdf): Section 2.1, the definitions of R-installation with abundance and peace (reprint p. 5, thesis PDF p. 154).
