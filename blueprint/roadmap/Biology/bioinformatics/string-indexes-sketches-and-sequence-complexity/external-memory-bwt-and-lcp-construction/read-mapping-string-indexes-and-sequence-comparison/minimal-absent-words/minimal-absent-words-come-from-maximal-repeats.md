# Minimal absent words come from maximal repeats

This page is about the minimal absent words of a string $S$: words that do not occur in $S$ although removing their first or their last character gives a word that does. It answers what kind of substring of $S$ the middle part $\alpha$ of such a word $l \alpha r$ must be.

**Setting.** Let $S$ be a string over a finite alphabet $\Sigma$, of length $|S|$, with $p$-th character $S[p]$ ($1 \le p \le |S|$) and substring $S[p_1..p_2]$ from position $p_1$ to position $p_2$; the same notation is used for any string $\gamma$. Add the virtual end characters $S[0] = \#$ and $S[|S| + 1] = \dagger$, not in $\Sigma$. For a substring $\alpha$ of $S$, its occurrence set $P_\alpha$ is the set of positions $p$ with $S[p..p + |\alpha| - 1] = \alpha$. For characters $l, r \in \Sigma$, $l \alpha r$ is the string $\alpha$ with $l$ added on its left and $r$ added on its right.

A **maximal repeated pair** is a triple $(p_1, p_2, \alpha)$ with $p_1 \ne p_2$ occurrences of $\alpha$ such that $S[p_1 - 1] \ne S[p_2 - 1]$ and $S[p_1 + |\alpha|] \ne S[p_2 + |\alpha|]$; $\alpha$ is a **maximal repeat** if some maximal repeated pair has the form $(p_1, p_2, \alpha)$.

A string $\gamma$ with $|\gamma| \ge 3$ is a **minimal absent word** of $S$ if $\gamma$ is not a substring of $S$ but both $\gamma[2..|\gamma|]$ and $\gamma[1..|\gamma| - 1]$ are.

**Theorem.** If $l \alpha r$ (with $l, r \in \Sigma$) is a minimal absent word of $S$, then $\alpha$ is a maximal repeat of $S$.

## Depends on

None.

## Proof depends on

None.

## Expansion

If $l \alpha r$ is absent while $l \alpha$ and $\alpha r$ occur, at positions $p_1$ and $p_2$ say, the character after the occurrence of $l \alpha$ cannot be $r$ and the character before the occurrence of $\alpha r$ cannot be $l$; hence the two occurrences of $\alpha$ differ on both sides, a maximal repeated pair.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia, J. M. O. S. Rodrigues, "On finding minimal absent words", BMC Bioinformatics 10 (2009) 137, Theorem 1, <https://doi.org/10.1186/1471-2105-10-137> (PMC2698904).
