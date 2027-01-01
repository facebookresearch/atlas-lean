# Whether an automorphism of a variety maps a point into a subvariety is undecidable

**Setting (Poonen).** A *variety* over a field $k$ is a scheme over $k$ that is separated and of finite type over $k$, and it is *nice* if it is smooth, projective and geometrically integral. So that inputs are finite objects, a complex variety is given by equations whose coefficients lie in a finitely generated subfield $K \subseteq \mathbb{C}$, itself given as the fraction field of $\mathbb{Z}[x_1, \dots, x_n]/(f_1, \dots, f_m)$ for explicit $f_i \in \mathbb{Z}[x_1, \dots, x_n]$ generating a prime ideal, an element of $K$ being written as a quotient of polynomials in the generators. $\operatorname{Aut} X$ is the group of automorphisms of $X$ as a variety. Inputs are encoded as natural numbers by a structural encoding, one that lists the polynomials $f_i$, the defining equations and the coordinates of points, is primitive recursive and has primitive recursive decoding; the source fixes no encoding, and the page assumes one of this kind.

No multi-stack machine [decides](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md), for a nice complex variety $X$ together with a nice subvariety $Z$ of $X$ and a closed point $x$ of $X$, whether some automorphism of $X$ maps $x$ into $Z$.

## Remarks

The source's claims beyond the statement above. It states a uniform version: there are a nice variety over $\mathbb Q$ and a rational point on it for which the problem, with only the subvariety as input, is already undecidable, the variety being chosen with the same automorphisms over $\mathbb Q$ and over $\mathbb C$ (Theorem 1.2 and the remark after it, p. 1; §5, p. 4); its proof in §5 is a sketch that asserts without proof that the resolutions in an algebraic family have bounded complexity. It also notes that both problems are decidable when $X$ is nice and of general type, since $\operatorname{Aut} X$ is then finite and computable (Remark 1.3, p. 2), which it states without proof. Along the way it proves [Hilbert's tenth problem stays undecidable for systems with a smooth projective closure](integer-solvability-undecidable-with-smooth-projective-closures.md) (Corollary 4.3, p. 4).

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Projectivity over a field](../../schemes-and-morphisms/projective-schemes-and-adic-thickenings/projective-space/is-projective.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

- [The automorphism orbit of a point on the exceptional divisor of a blown-up power of an elliptic curve](orbit-on-the-exceptional-divisor-of-a-blown-up-elliptic-power.md)
- [Hilbert's tenth problem stays undecidable for systems with a smooth projective closure](integer-solvability-undecidable-with-smooth-projective-closures.md)
- [Decidability transfers along mapping reductions](../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/tm2-decidable-of-many-one-reducible.md)

## Sources

- B. Poonen, *Automorphisms mapping a point into a subvariety*, Journal of Algebraic Geometry 20(4):785–794, 2011, doi:10.1090/S1056-3911-2011-00543-2; read as arXiv:0902.3571v1, <https://arxiv.org/abs/0902.3571v1>, whose numbering and page numbers are used: Theorem 1.1 with the conventions of §1 (p. 1), §3 (pp. 2–3), and the sentence after Corollary 4.3 (p. 4).
