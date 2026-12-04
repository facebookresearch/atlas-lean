# Internal choice holds in the discrete part

Let $p:\mathcal E\to\mathcal S$ be a pre-cohesive geometric morphism of elementary toposes,
and assume Stable Connected Codiscreteness. Then $p$ satisfies epi-continuity if and only
if $\mathcal S$ satisfies the **internal axiom of choice (IAC)**:

$$
\text{for every epi }e:A\to B\text{ and every }W\in\mathcal S,
\quad e^W:A^W\to B^W\text{ is epic}.
$$

When these equivalent conditions hold, the subtopos embedding given by
$p_*\dashv p^!$ identifies $\mathcal S$ with the double-negation sheaf subtopos
$\mathcal E_{\neg\neg}$, by an equivalence compatible with the inclusions into $\mathcal E$.

In particular, if $p$ is a category of cohesion and satisfies Stable Connected
Codiscreteness, the base satisfies IAC and this double-negation identification holds.
IAC is the preservation of epimorphisms by exponentiation; it is not the stronger
assertion that all epimorphisms have sections.

## Depends on

- [Pre-cohesive category](../categories-of-cohesion/pre-cohesive-category.md)
- [Category of cohesion](../categories-of-cohesion/category-of-cohesion.md)
- [Connected, explicit and stable codiscreteness](connected-codiscreteness.md)
- [Continuity and its epic and monic variants](../pre-cohesion-and-continuity/continuity-axiom.md)

## Proof depends on

- [Codiscrete fiberings realize epimorphisms](codiscrete-fiberings-realize-epis.md)
- [Powered points-to-pieces maps and epi-continuity](powered-points-to-pieces.md)
- [The codiscrete embedding over a Boolean base](codiscrete-embedding-over-boolean-base.md)
- [Internal choice implies Boolean logic](internal-choice-implies-boolean.md)

## Sources

- F. W. Lawvere and M. Menni, *Internal choice holds in the discrete part of any cohesive
  topos satisfying stable connected codiscreteness*, Theory and Applications of Categories 30
  (2015), 909–932, Theorem 9.3, its proof, and Corollary 9.4.
  [Paper](https://tac.mta.ca/tac/volumes/30/26/30-26.pdf).
- S. Mac Lane and I. Moerdijk, *Sheaves in Geometry and Logic*, Springer, 1992, §VI.1,
  for IAC and its distinction from split epimorphisms; §§V.1–V.2 for the sheaf subtopos.
