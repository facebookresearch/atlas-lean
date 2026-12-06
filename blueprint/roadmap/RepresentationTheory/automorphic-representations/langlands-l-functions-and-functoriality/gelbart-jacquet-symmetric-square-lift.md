# Gelbart–Jacquet symmetric-square functorial lift from GL₂ to GL₃

Every cuspidal automorphic representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_K)$ admits a strong functorial lift $\mathrm{Sym}^2(\pi)$ to $\mathrm{GL}_3(\mathbb{A}_K)$ matching Satake parameters $\mathrm{diag}(\alpha_v^2, \alpha_v\beta_v, \beta_v^2)$, which is cuspidal if and only if $\pi$ is not dihedral.

Let $K$ be a number field and let $\mathrm{Sym}^2$ from $\mathrm{GL}_2(\mathbb{C})$ to $\mathrm{GL}_3(\mathbb{C})$ be the three-dimensional irreducible symmetric-square representation of the dual group $\widehat{\mathrm{GL}_2}(\mathbb{C}) = \mathrm{GL}_2(\mathbb{C})$, sending a diagonal matrix $\mathrm{diag}(\alpha, \beta)$ to $\mathrm{diag}(\alpha^2, \alpha\beta, \beta^2)$. Let $\pi = \bigotimes'_v \pi_v$ be a cuspidal automorphic representation of $\mathrm{GL}_2(\mathbb{A}_K)$ with central character $\omega_\pi$.

Recall that $\pi$ is **dihedral** (monomial) if there exists a nontrivial quadratic idele class character $\eta$ of $K^\times \backslash \mathbb{A}_K^\times$ such that $\pi \otimes \eta \cong \pi$ (equivalently, $\pi$ is automorphically induced from an idele class character of the quadratic extension $E/K$ cut out by $\eta$).

**Theorem (Gelbart–Jacquet symmetric-square lift).** There exists a unique automorphic representation $\Pi = \mathrm{Sym}^2(\pi) = \bigotimes'_v \Pi_v$ of $\mathrm{GL}_3(\mathbb{A}_K)$ (or $\mathrm{Ad}(\pi) = \mathrm{Sym}^2(\pi) \otimes \omega_\pi^{-1}$, which is self-dual) such that:

1. **Local–global matching.** At every place $v$ of $K$, $\Pi_v$ is the local symmetric-square lift of $\pi_v$; in particular, at every unramified finite place $v$ with Satake parameter $A_{\pi_v} = \mathrm{diag}(\alpha_v, \beta_v)$, $\Pi_v$ is unramified with Satake parameter

    $$A_{\Pi_v} = \mathrm{diag}(\alpha_v^2,\; \alpha_v\beta_v,\; \beta_v^2) \in \mathrm{GL}_3(\mathbb{C}),$$

    and $L(s, \Pi \otimes \chi) = L(s, \pi, \mathrm{Sym}^2 \otimes \chi)$ for every idele class character $\chi$.
2. **Cuspidality criterion.** $\mathrm{Sym}^2(\pi)$ is a **cuspidal** automorphic representation of $\mathrm{GL}_3(\mathbb{A}_K)$ if and only if $\pi$ is **not dihedral**. If $\pi \cong \pi \otimes \eta$ for a nontrivial quadratic character $\eta$, then $\mathrm{Ad}(\pi)$ is an isobaric sum containing $\eta$ as a one-dimensional constituent.

## Expansion

That the local lift at every place is compatible with local Langlands parameters is not settled by a source checked at review, so it is kept out of the statement.

Break into: (1) local symmetric-square lifting at every archimedean and non-archimedean place $v$ and matching of local $L$- and $\varepsilon$-factors with Shimura / Rankin–Selberg twists; (2) analytic continuation, boundedness in vertical strips, and functional equation of the twisted symmetric-square $L$-functions $L(s, \pi, \mathrm{Sym}^2 \otimes \chi)$ via factoring $L(s, \pi \times \tilde{\pi} \otimes \chi)$ into $L(s, \chi)$ and $L(s, \mathrm{Ad}(\pi) \otimes \chi)$; (3) pole analysis characterizing dihedral $\pi$ by a pole of $L(s, \mathrm{Ad}(\pi) \otimes \eta)$ at $s = 1$; and (4) application of the $\mathrm{GL}_3$ Jacquet–Piatetski-Shapiro–Shalika converse theorem.

## Depends on

- [Principle of Langlands functoriality](langlands-functoriality-principle.md), for the general notion of functorial transfer along $\mathrm{Sym}^2 \colon {}^L\mathrm{GL}_2 \to {}^L\mathrm{GL}_3$
- [Cogdell–Piatetski-Shapiro converse theorem for GLₙ](cogdell-piatetski-shapiro-converse-theorem-gln.md), for the $\mathrm{GL}_3$ converse theorem ($n - 2 = 1$ twists by characters)
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for factoring $L(s, \pi \times \pi \otimes \chi)$ into $L(s, \pi, \mathrm{Sym}^2 \otimes \chi)$ and $L(s, \omega_\pi \chi)$

## Proof depends on

- [Cogdell–Piatetski-Shapiro converse theorem for GLₙ](cogdell-piatetski-shapiro-converse-theorem-gln.md), for proving automorphy of $\mathrm{Sym}^2(\pi)$ from niceness of $\mathrm{GL}_1$-twists
- [Rankin–Selberg L-functions for GLₙ × GLₘ](../automorphic-representations-of-gl-n/rankin-selberg-l-functions-for-gl-n.md), for the analytic properties and pole analysis of the symmetric-square $L$-function
- [Strong multiplicity one for GLₙ](../automorphic-representations-of-gl-n/strong-multiplicity-one-for-gl-n.md), for uniqueness of the lift $\mathrm{Sym}^2(\pi)$ on $\mathrm{GL}_3(\mathbb{A}_K)$

## Sources

- S. Gelbart and H. Jacquet, "A relation between automorphic representations of GL(2) and GL(3)", Ann. Sci. École Norm. Sup. (4) 11 (1978), 471–542, Theorem 9.3, pp. 534–541 ([Numdam](https://www.numdam.org/item/ASENS_1978_4_11_4_471_0/)).
- J. W. Cogdell, "Lectures on L-functions, converse theorems, and functoriality for GLₙ", Fields Institute Monographs 20, AMS, 2004, Lecture 11 (Functoriality) ([AMS](https://bookstore.ams.org/fim-20)).
