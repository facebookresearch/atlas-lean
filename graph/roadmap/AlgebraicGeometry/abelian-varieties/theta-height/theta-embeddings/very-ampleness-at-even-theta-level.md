# Very ampleness at an even theta level

Let $K$ be a field of characteristic zero and $A$ an abelian variety of dimension $g$ over $K$. Let $L$ be a symmetric ample line bundle on $A$, rigidified at the origin and inducing a principal polarization. Fix an even integer $r>0$ such that all geometric points killed by multiplication by $r^2$ are $K$-rational. Put $M=L^{\otimes r^2}$.

The line bundle $M$ is very ample over $K$: its sections generate it and the complete linear system map

$$
\iota_M:A\longrightarrow\mathbb P\big(H^0(A,M)\big)
$$

is a closed immersion over $K$.

## Depends on

- [Abelian varieties over a field](../../abelian-schemes/abelian-scheme.md)
- [Symmetry of a line bundle](../../fake-elliptic-curves/canonical-polarization-data/is-symmetric.md)
- [Polarization](../../polarization.md)
- [The complete linear system map](complete-linear-system-map.md)

## Proof depends on

- [Global generation of the square of an ample line bundle](global-generation-of-the-square.md)
- [Very ampleness of the square without a base divisor](very-ample-square-without-base-divisor.md)

## Expansion

Separate preservation of ampleness by positive powers and extension of the ground field, flat base change for global sections and evaluation, and descent of surjectivity and of the closed immersion from an algebraic closure. The two results on squares apply over that closure.

## Sources

- F. Pazuki, [*Theta height and Faltings height*](https://www.numdam.org/item/BSMF_2012__140_1_19_0.pdf), *Bulletin de la Société mathématique de France* **140** (2012), §2.3.1, pp. 27–28, and §2.3.3, p. 29, before (3); [arXiv:0907.1458v2](https://arxiv.org/pdf/0907.1458v2), pp. 7–9. This is the very ampleness assertion for the given $L$ and $r$.
- The Stacks Project, version `c3044306`, [Tag 01PT](https://stacks.math.columbia.edu/tag/01PT) and [Tag 0893](https://stacks.math.columbia.edu/tag/0893) for ampleness, [Tag 02KH](https://stacks.math.columbia.edu/tag/02KH) in degree zero and [Tag 02L6](https://stacks.math.columbia.edu/tag/02L6) for the field extension steps.
- J. S. Milne, [*Abelian Varieties*](https://www.jmilne.org/math/CourseNotes/AV.pdf), version 2.00 (2008), Chapter I, §6, p. 30, discusses the triple of an ample divisor, not the power $r^2$.
