# Simple Hurwitz numbers as integrals over the Hurwitz component of the branch locus

Work over $\mathbb{C}$. Let $g \ge 0$ and $d \ge 1$, let $\mu = (\mu_1, \dots, \mu_n)$ be a partition of $d$ with $n$ parts, and put $b = 2d + 2g - 2$, $k = \sum_{i=1}^n (\mu_i - 1) = d - n$ and $r = b - k = 2g - 2 + d + n$. Let $\overline{\mathcal{M}}_g(\mathbb{P}^1, d)$ be the moduli stack of stable maps of genus $g$ and degree $d$ to $\mathbb{P}^1$ with no marked points, with its virtual fundamental class of dimension $b$, and identify $\operatorname{Sym}^b \mathbb{P}^1$ with $\mathbb{P}^b$.

For a map $f \colon X \to \mathbb{P}^1$ from a nodal curve, a *special locus* is a connected component of the locus of $X$ where $f$ is not étale. It is one of the following, with the stated *ramification number*:

1. a nonsingular point of $X$ near which $f$ is analytically $x \mapsto x^e$ with $e > 1$: ramification number $e - 1$;
2. a node of $X$ whose two branches are branch points of orders $e_1$ and $e_2$: ramification number $e_1 + e_2$;
3. a connected curve of arithmetic genus $h$ contracted by $f$ and meeting $s$ branches of the rest of $X$, which are $c_1, \dots, c_s$-fold branch points: ramification number $2h - 2 + 2s + \sum_{j=1}^s (c_j - 1)$.

The *Fantechi–Pandharipande branch morphism* $\mathrm{Br} \colon \overline{\mathcal{M}}_g(\mathbb{P}^1, d) \to \mathbb{P}^b$ sends a stable map $f$ to its branch divisor $\sum_L r_L\, f(L)$, the sum over the special loci $L$ of $f$, with $r_L$ the ramification number of $L$.

Let $L_\infty \subset \mathbb{P}^b$ be the linear subspace of divisors of the form $k \cdot \infty + D$ with $\deg D = r$, and let $M = \mathrm{Br}^{-1}(L_\infty)$ be the stack-theoretic preimage. It carries the virtual class $[M]^{\mathrm{vir}}$ of dimension $r$ obtained by intersecting $[\overline{\mathcal{M}}_g(\mathbb{P}^1, d)]^{\mathrm{vir}}$ with the codimension-$k$ class $\mathrm{Br}^*[L_\infty]$. Write $\mathrm{br} \colon M \to L_\infty$ for the restriction of $\mathrm{Br}$, let $p \in L_\infty$ be the point $k \cdot \infty + r \cdot 0$, and let $M^\mu$ be the union, with its reduced structure, of the irreducible components of $M$ whose general member is a map from an irreducible curve with ramification profile $\mu$ over $\infty$.

**Theorem.** The connected simple Hurwitz number $h_{g;\mu}$, with unlabeled preimages over $\infty$, is

$$
h_{g;\mu} = \int_{M^\mu} \mathrm{br}^*[p].
$$

## Depends on

- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md)
- [Degree Moduli](../../../../../enumerative-geometry/stable-maps-and-quasimaps/hurwitz-branch-models/degree-moduli.md)
- [Divisor Scheme](../../../../../enumerative-geometry/stable-maps-and-quasimaps/hurwitz-branch-models/divisor-scheme.md)
- [Branch Model](../../../../../enumerative-geometry/stable-maps-and-quasimaps/hurwitz-branch-models/branch-model.md)
- The virtual fundamental class of $\overline{\mathcal{M}}_g(\mathbb{P}^1, d)$.

## Proof depends on

- [Simple and double Hurwitz numbers](../simple-and-double-hurwitz-numbers.md)
- The Kleiman–Bertini theorem.

## Expansion

The branch morphism is a morphism (Fantechi–Pandharipande), and for $r$ general points $p_1, \dots, p_r$ of $\mathbb{P}^1$ the preimage under $\mathrm{Br}|_{M^\mu}$ of the linear space of divisors $p_1 + \dots + p_r + D$, $\deg D = k$, consists of $h_{g;\mu}$ reduced points (Kleiman–Bertini, as in Fantechi–Pandharipande, Proposition 2).

## Sources

- T. Graber and R. Vakil, [*Hodge integrals and Hurwitz numbers via virtual localization*](https://doi.org/10.1023/A:1021791611677), *Compositio Mathematica* 135 (2003). Locators refer to [arXiv:math/0003028v1](https://arxiv.org/abs/math/0003028v1), the version read: §2.1 (p. 2), §3.1–3.2 (pp. 3–4), §3.7–3.8 (pp. 5–6), and §3.10 (p. 6) for the count by transpositions.
