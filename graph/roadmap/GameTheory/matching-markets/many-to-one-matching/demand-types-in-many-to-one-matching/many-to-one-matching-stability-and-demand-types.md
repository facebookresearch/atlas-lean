# Many-to-one matching, stability and demand types

Let $F$ be a finite set of firms, $W$ a finite set of workers, and $\varnothing$ the null firm, meaning unmatched; write $\tilde F = F \cup \{\varnothing\}$. Each worker $w$ has a strict, transitive and complete preference $\succ_w$ over $\tilde F$, with $f \succeq_w f'$ meaning $f \succ_w f'$ or $f = f'$, and each firm $f$ has one, $\succ_f$, over the subsets of $W$. The *choice* $\mathrm{Ch}_f(S)$ of firm $f$ from $S \subseteq W$ is its most preferred subset of $S$, and $\mathrm{Ch}_{\varnothing}(S) = S$.

A *matching* $\mu$ assigns each worker $\mu(w) \in \tilde F$ and each firm $f \in \tilde F$ a set $\mu(f) \subseteq W$, with $\mu(w) = f$ if and only if $w \in \mu(f)$. It is *individually rational* if $\mu(w) \succeq_w \varnothing$ for every worker and $\mu(f) = \mathrm{Ch}_f(\mu(f))$ for every firm $f \in F$. A firm $f$ and a set $S \subseteq W$ *block* $\mu$ if $f \succeq_w \mu(w)$ for every $w \in S$ and $S \succ_f \mu(f)$. A matching is *stable* if it is individually rational and no firm and set of workers block it. Firm $f$ has a *substitutable* preference if for every $S \subseteq W$ and distinct $w, w' \in S$, $w \in \mathrm{Ch}_f(S)$ implies $w \in \mathrm{Ch}_f(S \setminus \{w'\})$.

For $S \subseteq W$ let $\mathrm{ind}(S) \in \{0, 1\}^W$ be its indicator vector. The *demand type* of firm $f$ is the set $D_f$ of nonzero vectors

$$\mathrm{ind}(\mathrm{Ch}_f(S)) - \mathrm{ind}(\mathrm{Ch}_f(S'))$$

with $S' \subsetneq S \subseteq W$, and the firms' demand type is $D = \bigcup_{f \in F} D_f$. The source writes $D_f \subseteq \{0, 1\}^W$, but these differences can have entries $-1$, as in the source's own examples, so here $D_f \subseteq \{-1, 0, 1\}^W$. A finite set of vectors is *totally unimodular* if the matrix with these vectors as columns has every square submatrix of determinant $0$, $1$ or $-1$ (the notion of `Matrix.IsTotallyUnimodular` in Mathlib).

## Depends on

None: the model uses only finite sets, strict orders and integer matrices.

## Proof depends on

None: a definition has no proof.

## Sources

- Chao Huang, "Stable matching: An integer programming approach", Theoretical Economics 18 (2023), 37–63, Definitions 1–4 and the definition of total unimodularity (Sections 2.1–2.2). <https://doi.org/10.3982/TE4830>
