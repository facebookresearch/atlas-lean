# Reduced multree profile in O(mnk) time

This page is about the preprocessing step of the Robinson–Foulds supertree problem for multi-labeled gene-family trees. It asks what it costs to turn a profile of multrees into the profile of reduced singly-labeled trees.

**Definitions.** A multi-labeled tree (multree) $M$ is an unrooted tree whose leaves are labeled by species from a set $S$, a label possibly appearing on several leaves (gene copies); $S_M$ denotes the set of labels of $M$. Let $\mathcal{P}$ be a profile of multrees. For $M \in \mathcal{P}$, let $X(M)$ collapse every internal edge of $M$ that has some label on both sides, and let $M_X = R(X(M))$ delete all but one leaf of each label; $M_X$ is a (possibly non-binary) singly-labeled tree on the labels $S_M$ of $M$. Put $\mathcal{P}_X = \{M_X : M \in \mathcal{P}\}$. Write $n = |S|$ for the number of species, $k = |\mathcal{P}|$ for the number of multrees, and $m$ for the largest number of leaves in any multree of $\mathcal{P}$.

**Proposition.** For a profile $\mathcal{P}$ of multrees on $S$, $\mathcal{P}_X$ can be computed in $O(mnk)$ time for $k$ multrees with at most $m$ leaves on $n$ species.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. K. Molloy and T. Warnow, "FastMulRFS: fast and accurate species tree estimation under generic gene duplication and loss models", Bioinformatics 36 (Suppl. 1) (2020), i57–i65, Section 2.4, Step 1 (Algorithm 1 of its Supplementary Material). <https://doi.org/10.1093/bioinformatics/btaa444> PMCID: PMC7355287.
