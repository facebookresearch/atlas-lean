# Tamagawa’s étale Isom theorem over finite fields

Let $U$ and $V$ be smooth geometrically connected affine hyperbolic curves over a finite field
$k$. Choose geometric base points and write $\Pi_U,\Pi_V$ for the full arithmetic étale
fundamental groups. The natural map

$$
\operatorname{Isom}_{\mathrm{Sch}}(U,V)\longrightarrow
\operatorname{Isom}_{\mathrm{cont}}(\Pi_U,\Pi_V)/\operatorname{Inn}(\Pi_V)
$$

is bijective. Here one takes **scheme** isomorphisms, not only $k$-isomorphisms. On the right
one takes all continuous isomorphisms of the profinite groups, modulo postcomposition with
conjugation by any element of $\Pi_V$. Thus each outer class determines a unique isomorphism
of schemes.

## Depends on

- [Hyperbolic curves](hyperbolic-curves-and-isomorphism-conjecture.md)
- [The arithmetic and geometric fundamental groups](homotopy-exact-sequence-for-etale-fundamental-group.md)

## Proof depends on

- [Decomposition groups in the full fundamental group](affine-etale-decomposition-groups.md)
- [The multiplicative group as an Artin kernel](affine-artin-kernel.md)

## Expansion

After recovering multiplication, separate the reconstruction of addition on rational subfields
from the compatibility needed to recover addition on the whole function field. Track the
valuations and the reductions of units at infinity. Carry out the reconstruction compatibly on
finite étale covers so as to recover the given group isomorphism, not just the isomorphism type
of the curve.

## Sources

- Mohamed Saïdi and Akio Tamagawa, [*A Prime-to-$p$ Version of Grothendieck’s Anabelian Conjecture for Hyperbolic Curves over Finite Fields of Characteristic $p>0$*](https://ems.press/journals/prims/articles/2128),
  Publ. RIMS 45 (2009), §0, theorem attributed to Tamagawa and Mochizuki and the following
  paragraph, pp. 135–136 (the full group, expressed using the unique diagram of universal
  covers); §1, Definition 1.14(ii), p. 150, for inner conjugation.
- Hiroaki Nakamura, Akio Tamagawa and Shinichi Mochizuki,
  [*The Grothendieck Conjecture on the Fundamental Groups of Algebraic Curves*](https://www.kurims.kyoto-u.ac.jp/~motizuki/The%20Grothendieck%20Conjecture%20on%20the%20Fundamental%20Groups%20of%20Algebraic%20Curves.pdf),
  Sugaku 50 (1998), authors’ English text, §3.1, pp. 9–11, especially step (iii).
