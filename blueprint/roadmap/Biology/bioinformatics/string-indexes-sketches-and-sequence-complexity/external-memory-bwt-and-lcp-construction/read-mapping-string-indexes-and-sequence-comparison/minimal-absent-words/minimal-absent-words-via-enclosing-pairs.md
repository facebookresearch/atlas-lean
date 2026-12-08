# Minimal absent words via enclosing pairs

This page is about deciding, from the occurrences of one substring $\alpha$ of a string $S$, which extensions $l \alpha r$ of $\alpha$ by one character on each side are minimal absent words of $S$. The question is answered in terms of the pairs of characters that enclose the occurrences of $\alpha$.

**Setting.** Let $S$ be a string over a finite alphabet $\Sigma$, of length $|S|$, with $p$-th character $S[p]$ ($1 \le p \le |S|$) and substring $S[p_1..p_2]$ from position $p_1$ to position $p_2$; the same notation is used for any string $\gamma$. Add the virtual end characters $S[0] = \#$ and $S[|S| + 1] = \dagger$, not in $\Sigma$. For a substring $\alpha$ of $S$, its occurrence set $P_\alpha$ is the set of positions $p$ with $S[p..p + |\alpha| - 1] = \alpha$. Let $\mathcal{L}_\alpha = \{ S[p-1] : p \in P_\alpha \}$ and $\mathcal{R}_\alpha = \{ S[p + |\alpha|] : p \in P_\alpha \}$ be the sets of characters immediately left and right of the occurrences of $\alpha$, and let

$$\mathcal{E}_\alpha = \{ (S[p-1], S[p + |\alpha|]) : p \in P_\alpha \} \subseteq (\Sigma \cup \{\#\}) \times (\Sigma \cup \{\dagger\})$$

be the set of enclosing character pairs. For characters $l, r \in \Sigma$, $l \alpha r$ is the string $\alpha$ with $l$ added on its left and $r$ added on its right.

A string $\gamma$ with $|\gamma| \ge 3$ is a **minimal absent word** of $S$ if $\gamma$ is not a substring of $S$ but both $\gamma[2..|\gamma|]$ and $\gamma[1..|\gamma| - 1]$ are.

**Theorem.** For a nonempty substring $\alpha$ of $S$, $l \in \mathcal{L}_\alpha \cap \Sigma$ and $r \in \mathcal{R}_\alpha \cap \Sigma$, the string $l \alpha r$ is a minimal absent word of $S$ if and only if $(l, r) \notin \mathcal{E}_\alpha$.

The source considers only nonempty $\alpha$ ("The restriction could be removed by allowing $\alpha$ to be the empty string. For the sake of clarity, we do not consider this case here."), and the hypothesis is needed: for $S = ab$, $\alpha$ empty, $l = b$ and $r = a$, the pair $(b, a)$ encloses no occurrence of the empty word, yet $ba$ has length $2$ and is not a minimal absent word in the sense above.

## Depends on

None.

## Proof depends on

None.

## Expansion

The theorem restates minimal absence locally: $l \alpha$ and $\alpha r$ occur exactly when $l \in \mathcal{L}_\alpha$ and $r \in \mathcal{R}_\alpha$, and $l \alpha r$ occurs exactly when $(l, r)$ encloses some occurrence of $\alpha$.

## Sources

- A. J. Pinho, P. J. S. G. Ferreira, S. P. Garcia, J. M. O. S. Rodrigues, "On finding minimal absent words", BMC Bioinformatics 10 (2009) 137, Theorem 2, <https://doi.org/10.1186/1471-2105-10-137> (PMC2698904).
