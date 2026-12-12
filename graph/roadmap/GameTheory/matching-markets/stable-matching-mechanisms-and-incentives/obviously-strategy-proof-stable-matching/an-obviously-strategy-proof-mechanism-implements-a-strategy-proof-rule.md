# An obviously strategy-proof mechanism implements a strategy-proof rule

If an [extensive-form matching mechanism](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md) $I$ is obviously strategy-proof for a man $m$, then the rule $C^I$ it implements is strategy-proof for $m$. That is, for every profile $\bar p$ and every list $p'_m$, man $m$ weakly prefers $C^I_m(\bar p)$ to $C^I_m(p'_m, \bar p_{-m})$ under $p_m$.

## Depends on

- [Extensive-form matching mechanisms and obvious strategy-proofness](extensive-form-matching-mechanisms-and-obvious-strategy-proofness.md)

## Proof depends on

None beyond the statement prerequisites.

Let $\bar p' = (p'_m, \bar p_{-m})$. If $\bar p$ and $\bar p'$ pass through the same leaf, the outcomes agree. Otherwise let $n$ be the last node through which both pass. The two profiles leave $n$ along different edges, and they differ only in $m$'s list, so $Q(n) = m$ and $p_m$, $p'_m$ diverge at $n$. Obvious strategy-proofness at $n$ gives that $m$ weakly prefers $C^I_m(\bar p)$ to $C^I_m(\bar p')$ under $p_m$.

## Sources

- Itai Ashlagi and Yannai A. Gonczarowski, "Stable matching mechanisms are not obviously strategy-proof", Journal of Economic Theory (2018), as numbered in the authors' arXiv version (v5), Section 2.2, the discussion after Definition 3. <https://doi.org/10.1016/j.jet.2018.07.001>
