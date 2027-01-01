# Tamagawa’s affine Isom theorem in characteristic zero

Let $k$ be a finitely generated field extension of $\mathbb Q$, and $U,V$ smooth geometrically
connected affine hyperbolic curves over $k$. Choose geometric base points over a fixed algebraic
closure $\bar k$ and write $G_k=\operatorname{Gal}(\bar k/k)$. For $W=U,V$ let $\Pi_W$ be
its arithmetic étale fundamental group, $p_W:\Pi_W\to G_k$ the structure map and
$\Delta_W=\pi_1^{\mathrm{\acute et}}(W_{\bar k})$ its geometric kernel.

The natural map

$$
\operatorname{Isom}_k(U,V)\longrightarrow
\{\alpha:\Pi_U\xrightarrow{\sim}\Pi_V\mid p_V\circ\alpha=p_U\}/\Delta_V
$$

is bijective. The isomorphisms on the right are continuous and $\Delta_V$ acts by conjugating
in the target. Thus the base field is fixed and only **geometric** conjugations are factored out.

## Depends on

- [Hyperbolic curves and the Isom conjecture](hyperbolic-curves-and-isomorphism-conjecture.md)
- [The homotopy exact sequence](homotopy-exact-sequence-for-etale-fundamental-group.md)

## Proof depends on

- [Mochizuki’s Hom theorem](mochizuki-theorem-over-sub-p-adic-fields/hom-theorem-for-smooth-varieties.md), in its full profinite form

## Informally uses

- [Specialization at good primes](tame-specialization-good-primes.md), for the number-field step
  of the alternative specialization approach

## Sources

- Shinichi Mochizuki, [*The Local Pro-p Anabelian Geometry of Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Local%20Pro-p%20Anabelian%20Geometry%20of%20Curves.pdf),
  Inventiones Mathematicae 138 (1999), introduction, Theorem A and the following remarks (1)–(3),
  especially the profinite Isom case in (3), pp. 2–3 of the author’s version; historical
  discussion on p. 6 for Tamagawa’s affine case.
- Hiroaki Nakamura, Akio Tamagawa and Shinichi Mochizuki,
  [*The Grothendieck Conjecture on the Fundamental Groups of Algebraic Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Grothendieck%20Conjecture%20on%20the%20Fundamental%20Groups%20of%20Algebraic%20Curves.pdf),
  Sugaku 50 (1998), authors’ English text, §3.2, pp. 11–12, for the specialization approach,
  and §5.1, Theorem 5.1 and the examples of sub-$p$-adic fields, p. 16.
