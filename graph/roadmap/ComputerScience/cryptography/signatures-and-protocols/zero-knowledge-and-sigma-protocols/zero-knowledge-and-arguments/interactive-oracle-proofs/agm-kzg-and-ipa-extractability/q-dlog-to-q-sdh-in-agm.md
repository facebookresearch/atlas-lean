# Tight reduction from q-DLOG to q-SDH in the algebraic group model

In the algebraic group model over a bilinear group, breaking the $q$-strong Diffie–Hellman assumption reduces to solving the $q$-discrete logarithm problem, with an additive loss in advantage.

Let $(\mathbb{G}_1, \mathbb{G}_2, \mathbb{G}_T, e)$ be a bilinear group of type 1, 2 or 3 and prime order $p$, with generators $g_1$ and $g_2$, and let $q \ge 1$ be an integer. The *$q$-discrete logarithm ($q$-DLOG) problem* gives $g_1^{x^i}$ and $g_2^{x^i}$ for $0 \le i \le q$ and uniform $x \leftarrow \mathbb{F}_p$, and asks to output $x$. The *$q$-strong Diffie–Hellman ($q$-SDH) problem* gives the same powers of $x$ in both source groups and asks for a pair $(c, h) \in \mathbb{F}_p \times \mathbb{G}_1$ with $c \ne -x$ and $h = g_1^{(x + c)^{-1}}$.

**Theorem (Bauer–Fuchsbauer–Loss).** If $q$-DLOG is $(t, \varepsilon)$-hard, then $q$-SDH is $(t', \varepsilon')$-hard for algebraic adversaries, with $t' \approx t$ and $\varepsilon' \le \varepsilon + d_\tau/(p - 1)$, where $d_\tau$ is the degree parameter of the target fraction in the source's Theorem 4.

## Depends on

- [The algebraic group model (AGM)](algebraic-group-model.md)
- [Pairing-based assumptions: BDH and t-SDH](../../../../../public-key/advanced-encryption-and-pairings/pairing-based-assumptions-bdh-and-t-sdh.md)

## Proof depends on

- [The algebraic group model (AGM)](algebraic-group-model.md)
- [Pairing-based assumptions: BDH and t-SDH](../../../../../public-key/advanced-encryption-and-pairings/pairing-based-assumptions-bdh-and-t-sdh.md)

## Sources

- B. Bauer, G. Fuchsbauer, and J. Loss, "A Classification of Computational Assumptions in the Algebraic Group Model", *CRYPTO 2020*, LNCS 12171, Section 6 (the paragraph on the $q$-strong DH assumption) and Theorem 4 ([DOI 10.1007/978-3-030-56880-1_5](https://doi.org/10.1007/978-3-030-56880-1_5)).
- G. Fuchsbauer, E. Kiltz, and J. Loss, "The Algebraic Group Model and its Applications", *CRYPTO 2018*, LNCS 10992 ([DOI 10.1007/978-3-319-96881-0_2](https://doi.org/10.1007/978-3-319-96881-0_2)).
