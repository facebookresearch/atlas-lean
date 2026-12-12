# Stable many-to-one matching

Consider a [many-to-one matching market](many-to-one-matching-stability-and-demand-types.md) with a finite set $W$ of workers. For each firm $f \in F$, let $\mathrm{Ch}_f(S)$ be its most preferred subset of $S \subseteq W$. Write $a \succeq_w b$ when worker $w$ prefers $a$ to $b$ or $a=b$.

A matching $\mu$ assigns each worker $w$ a firm or the unmatched option $\varnothing$. The [roster](../../stable-matching-mechanisms-and-incentives/roster.md) $\mu(f)$ of firm $f$ consists of the workers assigned to it. The matching is individually rational if $\mu(w) \succeq_w \varnothing$ for every $w$ and $\mathrm{Ch}_f(\mu(f))=\mu(f)$ for every $f \in F$.

A firm $f \in F$ and a set $S \subseteq W$ block $\mu$ if $f \succeq_w \mu(w)$ for every $w \in S$ and $S \succ_f \mu(f)$. The matching is stable if it is individually rational and no such firm and set block it.

## Sources

- Chao Huang, "Stable matching: An integer programming approach", Theoretical Economics 18 (2023), 37–63, Section 2.1, Definitions 1 and 2. <https://doi.org/10.3982/TE4830>
