# Tamagawa’s tame Isom theorem over finite fields

Let $U$ and $V$ be smooth geometrically connected affine hyperbolic curves over finite fields.
Write $\Pi_U^t,\Pi_V^t$ for their arithmetic tame fundamental groups. The natural map

$$
\operatorname{Isom}_{\mathrm{Sch}}(U,V)\longrightarrow
\operatorname{Isom}_{\mathrm{cont}}(\Pi_U^t,\Pi_V^t)/\operatorname{Inn}(\Pi_V^t)
$$

is bijective. The left side consists of isomorphisms of schemes. On the right one takes all
continuous group isomorphisms, identifying two when they differ by conjugation in the entire
target group. No identification of the fields is prescribed.

## Depends on

- [Hyperbolic curves](hyperbolic-curves-and-isomorphism-conjecture.md)
- [Tame fundamental groups](tame-point-subgroups.md)

## Proof depends on

- [Recovery of Frobenius from the tame group](tame-cover-point-counts.md)
- [Recognizing inertia and decomposition groups at tame cusps](tame-cuspidal-inertia.md)
- [Recognizing decomposition groups over the open curve](tame-interior-decomposition.md)

## Expansion

Use the geometric kernel and Frobenius recovered from the group to apply the point recognition
results. Separate the tame reconstruction of multiplication from the recovery of addition and
check compatibility on covers. The local data
at the missing points must be taken in the tame quotient.

## Sources

- Jakob Stix, [*Affine anabelian curves in positive characteristic*](https://arxiv.org/abs/math/0206188v1),
  Compositio Mathematica 134 (2002), §3, the definition of exterior morphisms on p. 4 and
  Theorem 3.4 on p. 6 of the author’s version, restricted to affine curves.
- Hiroaki Nakamura, Akio Tamagawa and Shinichi Mochizuki,
  [*The Grothendieck Conjecture on the Fundamental Groups of Algebraic Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Grothendieck%20Conjecture%20on%20the%20Fundamental%20Groups%20of%20Algebraic%20Curves.pdf),
  Sugaku 50 (1998), authors’ English text, §3.1 and opening of §3.2, pp. 9–11.
- Mohamed Saïdi and Akio Tamagawa, [*A Prime-to-$p$ Version of Grothendieck’s Anabelian Conjecture for Hyperbolic Curves over Finite Fields of Characteristic $p>0$*](https://ems.press/journals/prims/articles/2128),
  Publ. RIMS 45 (2009), §1 with all primes, Proposition 1.15(i), (viii), Theorems 1.18 and 1.24.
