# Covering all but n-c c-tuples gives traceability

This page asks how many of the $c$-subsets of a taxon set must lie inside some taxon set of a collection before the collection is guaranteed to be fixing taxon $c$-traceable.

**Setting.** Let $X$ be a set of $n$ taxa and $\mathcal S = \{Y_1,\dots,Y_k\}$ a collection of subsets of $X$ (the taxon sets of the available loci). Let $c$ be a positive integer with $c \le n$. A $c$-subset $C \subseteq X$ is **covered** by elements of $\mathcal S$ if $C \subseteq Y_j$ for some $j$, and it is a **cross $c$-tuple** if $C \not\subseteq Y_j$ for all $j$.

A taxon $x \notin C$ is a **fixing taxon** of the cross $c$-tuple $C = \{x_1,\dots,x_c\}$ if each of the $c$ sets $(C\setminus\{x_i\})\cup\{x\}$ is contained in some $Y_j$. A cross $c$-tuple $C = \{x_1,\dots,x_c\}$ is **fixing-taxon resolvable** if there is $x \notin C$ such that each set $C_i = (C\setminus\{x_i\})\cup\{x\}$ meets one of three conditions. Either $C_i$ is not a cross tuple, or it has a fixing taxon, or it is reached at the end of a chain of cross tuples $C'_1,\dots,C'_l = C_i$ in which $C'_1$ has a fixing taxon and each later tuple has a fixing taxon once the earlier ones are counted as resolved. $\mathcal S$ is **fixing taxon ($c$-)traceable** if, resolving tuples in this way, every cross $c$-tuple is eventually resolved.

**Theorem.** If at least $\binom nc - n + c$ of the $c$-subsets of $X$ are covered by elements of $\mathcal S$, then $\mathcal S$ is fixing taxon $c$-traceable.

## Sources

- Mareike Fischer, Janne Pott, "Perfect taxon sampling and fixing taxon traceability: Introducing a class of phylogenetically decisive collections of taxon sets", arXiv (2012). Theorem 3.15. <https://doi.org/10.48550/arXiv.1206.3472>. Published version: Bulletin of Mathematical Biology 87(7) (2025), article 94, <https://doi.org/10.1007/s11538-025-01457-7>; the locator refers to the arXiv version.
