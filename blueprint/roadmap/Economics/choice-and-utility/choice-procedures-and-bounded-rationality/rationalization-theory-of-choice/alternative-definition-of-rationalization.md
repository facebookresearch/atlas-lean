# The alternative definition of rationalization gives the same constraint functions

*Setting.* Issues, rationales (arbitrary binary relations on the finite set $A$), $\psi_{\mathcal R}$, constraint functions and heredity are as on [the minimum constraint page](minimum-constraint-rationalization.md). Under the *alternative definition*, an option $x \in B$ is rationalized by a rationale $R$ if no $y \in B$ with $y \ne x$ has $y \mathrel{R} x$; for a finite set $\mathcal R$ of rationales, $\tilde\psi_{\mathcal R}(B)$ is the set of $x \in B$ rationalized in this sense by some member of $\mathcal R$.

**Proposition.**

1. For every finite nonempty set $\mathcal R$ of rationales, $\tilde\psi_{\mathcal R}$ is hereditary: $B \subseteq B^*$ implies

    $$\tilde\psi_{\mathcal R}(B^*) \cap B \subseteq \tilde\psi_{\mathcal R}(B).$$

2. For every hereditary constraint function $\psi$ there is a finite set $\mathcal R$ of rationales with $\tilde\psi_{\mathcal R} = \psi$. Consequently a constraint function equals some $\tilde\psi_{\mathcal R}$ if and only if it equals some $\psi_{\mathcal R}$.

## Depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)

## Proof depends on

- [Minimum constraint rationalization identifies binary-choice preferences and constraints](minimum-constraint-rationalization.md)

Proof.

1. If no $y \in B^* \setminus \{x\}$ has $y \mathrel{R} x$, no $y \in B \setminus \{x\}$ does.
2. Let $\psi$ be hereditary. For an issue $B$ and $x \in \psi(B)$, let $T_{B,x}$ relate $u$ to $v$ whenever $u \ne v$ and either $v \ne x$, or $v = x$ and $u \notin B$. Let $\mathcal R$ be the set of these rationales. Under $T_{B,x}$, an option $v \ne x$ of an issue $B'$ is rationalized only if $B' = \{v\}$, and $x \in B'$ is rationalized exactly when $B' \setminus \{x\} \subseteq B$, that is, when $B' \subseteq B$.
    - If $z \in \psi(B')$, then $T_{B',z}$ rationalizes $z$ in $B'$.
    - If some $T_{B,x}$ rationalizes $z \in B'$, then either $B' = \{z\}$, where $\psi(B') = \{z\}$; or $z = x$ and $B' \subseteq B$, where heredity gives $z \in \psi(B) \cap B' \subseteq \psi(B')$.

    So $\tilde\psi_{\mathcal R} = \psi$. The last claim follows from part 1, part 2 and part 1 of the minimum constraint page: among constraint functions, both families are exactly the hereditary ones.

The source's Proposition 7 states the equivalence of heredity with representability under both definitions; this page states it for arbitrary rationales. The source uses the equivalence to show that its results are the same under both definitions of rationalization.

## Sources

- V. Cherepanov, T. Feddersen and A. Sandroni, "Rationalization", *Theoretical Economics* 8(3) (2013), 775–800, <https://doi.org/10.3982/TE970>, Section 3 (the alternative definition of rationalization and footnote 2, p. 779), and Appendix A.3, the constraint $\tilde\psi_{\mathcal R}$ and Proposition 7 with its proof, pp. 791–792.
