# The $p$-local idempotent splitting of the Burnside ring

Let $G$ be a finite group, $p$ a prime, and $R=A(G)_{(p)}$. For a $p$-perfect subgroup $L\leq G$, let $e=\epsilon_L^G$ be its Dress idempotent. The localization $R[e^{-1}]$ is canonically isomorphic to $eR$, with unit $e$. The product of the canonical localization maps

$$
R\longrightarrow\prod_{[L]} R[(\epsilon_L^G)^{-1}]
$$

is a ring isomorphism, where $[L]$ runs over the $G$-conjugacy classes of $p$-perfect subgroups of $G$.

## Proof sketch

The ring map $x\mapsto ex$ sends $e$ to the unit of $eR$. Its induced map $R[e^{-1}]\to eR$ has inverse $ex\mapsto x/1$: the idempotent $e$ becomes $1$ in the localization. The Dress idempotents are pairwise orthogonal and sum to $1$, so the inverse to the product map, with factors written as $eR$, sums the components in $R$.

The localized mark homomorphism gives $\phi_H(ex)=\phi_H(e)\phi_H(x)$. By the Dress mark formula this is $\phi_H(x)$ when $O^p(H)$ is conjugate to $L$ in $G$, and zero otherwise.

## Depends on

- [Dress’s $p$-local Burnside idempotents](dress-p-local-burnside-idempotents.md)

## Proof depends on

- [The mark homomorphism of finite group actions](finite-set-mark-homomorphism.md)
- [Induced map on localizations away from an element](../../../../RingTheory/ideals-and-constructions/localization-away-from-an-element-and-prime-avoi/exists-ring-hom-away-comp-eq.md)

## Sources

- Benjamin Böhme, *Multiplicativity of the idempotent splittings of the Burnside ring and the G-sphere spectrum*, Adv. Math. **347** (2019), 904–939 — [author version](https://arxiv.org/abs/1802.01938v3), §3.1, pp. 17–18, for $P=\{p\}$, injectivity of the localized mark map, and Theorem 3.4; §3.2, Corollary 3.7 and Remark 3.11, p. 19, for the ring product and the individual localizations.
