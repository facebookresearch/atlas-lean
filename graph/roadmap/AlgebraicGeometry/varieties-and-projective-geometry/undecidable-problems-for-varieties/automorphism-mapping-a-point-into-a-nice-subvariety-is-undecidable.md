# Whether an automorphism of a variety maps a point into a subvariety is undecidable

No algorithm decides, given a smooth projective geometrically integral complex variety $X$, a closed point $x \in X$ and a smooth projective geometrically integral subvariety $Z \subseteq X$, whether some automorphism of $X$ maps $x$ into $Z$.

**Setting (Poonen).** A *variety* over a field $k$ is a separated scheme of finite type over $k$, and it is *nice* if it is smooth, projective and geometrically integral. So that inputs are finite objects, a complex variety is given by equations whose coefficients lie in a finitely generated subfield $K \subseteq \mathbb{C}$, itself given as the fraction field of $\mathbb{Z}[x_1, \dots, x_n]/(f_1, \dots, f_m)$ for explicit $f_i \in \mathbb{Z}[x_1, \dots, x_n]$ generating a prime ideal, with elements of $K$ written as rational expressions in the generators. $\operatorname{Aut} X$ is the group of automorphisms of $X$ as a variety.

**Theorem (Poonen).** There is no algorithm that, given a nice complex variety $X$, a closed point $x \in X$ and a nice subvariety $Z \subseteq X$, decides whether there is an automorphism of $X$ mapping $x$ into $Z$ (Theorem 1.1 of arXiv:0902.3571v1).

The source also proves [a uniform version](uniform-undecidability-of-automorphism-orbits-meeting-a-subvariety.md), and both problems are [decidable for varieties of general type](automorphism-orbits-decidable-for-varieties-of-general-type.md).

## Proof sketch

Fix an elliptic curve $E/\mathbb Q$ with $\operatorname{End}_{\overline{\mathbb Q}} E=\mathbb Z$ and a rational point $P$ of infinite order (the paper gives Cremona 37A1). For $n\ge3$, blow up $E^n$ at the image $S'$ of the finite lattice set under $(m_i)\mapsto(m_iP)$. Every automorphism of the blowup descends to $x\mapsto Ax+b$ preserving $S'$. Since $0\in S'$, its translation $b$ lies in $S'\subseteq(\mathbb ZP)^n$. Thus it acts on the whole embedded lattice; the finite-set lemma identifies the stabilizer with $G$, which has zero translation. Conversely, those integral linear maps lift, so all resulting automorphisms are defined over $\mathbb Q$.

The divisor above zero is $\mathbb P(T_0E^n)\simeq\mathbb P^{n-1}$. The lifted action on it is the projectivization of $A$; the orbit of $x=(0:\cdots:0:1)$ has precisely the affine coordinates in $\mathbb Z^{n-1}$ in the last-coordinate chart, since the last column is $(a_1,\ldots,a_n)$ with $a_n=\pm1$. Use a promised instance of the smooth-projective-closure version of Hilbert's tenth problem in $n-1$ variables (pad by zero coordinates if necessary). Take $Z$ to be the scheme-theoretic projective closure of the affine solution scheme in this divisor. It is computable by homogenizing the defining ideal and saturating by the last coordinate. It agrees with the original affine zero set in the last-coordinate chart, and smoothness and geometric integrality hold by the promise. Therefore an orbit point lies in $Z$ exactly when the input system has an integer solution. The rational construction also yields the stated complex instance by base extension.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/varieties-over-a-field/is-variety.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Projectivity over a field](../../not-yet-classified/projective-space/is-projective.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

- [A finite subset of ℤ^n whose affine stabilizer is a prescribed group](finite-subset-of-z-n-with-prescribed-affine-stabilizer.md)
- [Automorphisms of a power of an elliptic curve without complex multiplication](automorphisms-of-a-power-of-an-elliptic-curve.md)
- [Automorphisms of a blowup of a power of an elliptic curve at finitely many points](automorphisms-of-a-blowup-of-a-power-of-an-elliptic-curve.md)
- [Hilbert's tenth problem stays undecidable for equations with smooth projective closure](hilbert-tenth-problem-with-smooth-projective-closure.md)

## Proof depends on

None beyond the preceding construction results.

## Sources

- B. Poonen, "Automorphisms mapping a point into a subvariety", *Journal of Algebraic Geometry* 20(4):785–794, 2011, doi:[10.1090/S1056-3911-2011-00543-2](https://doi.org/10.1090/S1056-3911-2011-00543-2); read as arXiv:0902.3571v1 ([arXiv](https://arxiv.org/abs/0902.3571v1)), whose numbering is used: Theorem 1.1 with the conventions of Section 1, Section 3, and the sentence after Corollary 4.3.
