# Tight reduction from q-DLOG to q-SDH in the algebraic group model

In the algebraic group model over a prime-order group, breaking the $q$-strong Diffie–Hellman assumption reduces tightly to solving the $q$-discrete logarithm problem with no loss in advantage.

Let $\mathbb{G}$ be a cyclic group of prime order $p$ with generator $g$, and let $q \ge 1$ be an integer. The *$q$-discrete logarithm ($q$-DLOG) problem* gives $(g, g^x, g^{x^2}, \dots, g^{x^q})$ for uniform $x \leftarrow \mathbb{F}_p$ and asks to output $x$. The *$q$-strong Diffie–Hellman ($q$-SDH) problem* gives the same tuple and asks for a pair $(c, h) \in \mathbb{F}_p \times \mathbb{G}$ with $c \ne -x$ and $h = g^{(x + c)^{-1}}$.

**Theorem (Bauer–Fuchsbauer–Loss).** For every algebraic adversary $\mathcal{A}$ against $q$-SDH running in time $T$, there is an explicit probabilistic polynomial-time reduction $\mathcal{B}$ solving $q$-DLOG in time $T + \mathrm{poly}(q, \log p)$ such that

$$
\mathrm{Adv}^{q\text{-}\mathrm{DLOG}}(\mathcal{B}) \ge \mathrm{Adv}^{q\text{-}\mathrm{SDH}}(\mathcal{A}).
$$

## Proof sketch

Given a $q$-DLOG challenge $(g, g^x, \dots, g^{x^q})$, pass it unchanged to $\mathcal{A}$. When $\mathcal{A}$ outputs a valid $q$-SDH pair $(c, h)$ together with its algebraic representation $(a_0, \dots, a_q) \in \mathbb{F}_p^{q+1}$ such that $h = \prod_{i=0}^q (g^{x^i})^{a_i} = g^{F(x)}$ for $F(X) = \sum_{i=0}^q a_i X^i$, the verification condition $h^{x + c} = g$ implies $(X + c) F(X) - 1$ vanishes at $X = x$. Because $(X + c) F(X) - 1$ cannot be the zero polynomial in $\mathbb{F}_p[X]$ (as $X + c$ is non-invertible in $\mathbb{F}_p[X]$), its degree is at most $q + 1$. Finding the roots of $(X + c) F(X) - 1$ over $\mathbb{F}_p$ (e.g., via randomized Cantor–Zassenhaus factorization) and testing each root $r$ against $g^r = g^x$ recovers $x$ whenever $\mathcal{A}$ succeeds.

## Depends on

- [The algebraic group model (AGM)](algebraic-group-model.md)
- [Pairing-based assumptions: BDH and t-SDH](../../../../public-key/advanced-encryption-and-pairings/pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [The algebraic group model (AGM)](algebraic-group-model.md)
- [Pairing-based assumptions: BDH and t-SDH](../../../../public-key/advanced-encryption-and-pairings/pairing-based-assumptions-bdh-and-t-sdh.md)

## Sources

- B. Bauer, G. Fuchsbauer, and J. Loss, "A Classification of Computational Assumptions in the Algebraic Group Model", *CRYPTO 2020*, LNCS 12171, Section 3 ([DOI 10.1007/978-3-030-56880-1_5](https://doi.org/10.1007/978-3-030-56880-1_5)).
- G. Fuchsbauer, E. Kiltz, and J. Loss, "The Algebraic Group Model and its Applications", *CRYPTO 2018*, LNCS 10992 ([DOI 10.1007/978-3-319-96881-0_2](https://doi.org/10.1007/978-3-319-96881-0_2)).
