# Unit-ideal test for a smooth pole variety

Let $K\subseteq\mathbb C$ be a subfield, $d\ge1$, and let $q\in K[z_1,\ldots,z_d]$ be nonconstant and square-free over $\mathbb C$: up to a nonzero constant factor, $q$ is its own square-free part, the product of its distinct irreducible factors over $\mathbb C$. Let $V=\{z\in\mathbb C^d:q(z)=0\}$, let

$$J=(q,\partial_1q,\ldots,\partial_dq)\subseteq K[z_1,\ldots,z_d],$$

where $\partial_j=\partial/\partial z_j$, fix a monomial order, and let $G$ be the [reduced Gröbner basis](reduced-groebner-basis.md) of $J$ ([unique](uniqueness-of-the-reduced-groebner-basis.md)). The following are equivalent:

1. $V$ is [smooth](smooth-points-of-a-pole-hypersurface.md): $q,\partial_1q,\ldots,\partial_dq$ have no common zero in $\mathbb C^d$;
2. $J$ is the unit ideal $K[z_1,\ldots,z_d]$;
3. $1\in G$;
4. $G=\{1\}$.

When they hold, $V$ is a complex submanifold of $\mathbb C^d$ of dimension $d-1$ near each of its points. The test includes the points of $V$ with zero coordinates, and it uses the square-free polynomial $q$, not a polynomial with repeated factors such as a power of $q$.

## Depends on

- [Smooth points of a pole hypersurface](smooth-points-of-a-pole-hypersurface.md)
- [Reduced Gröbner basis](reduced-groebner-basis.md)
- [Uniqueness of the reduced Gröbner basis](uniqueness-of-the-reduced-groebner-basis.md)

## Proof depends on

- [Hilbert's Nullstellensatz](../../../../../../RingTheory/ideals-and-constructions/hilbert-s-nullstellensatz/hilbert-nullstellensatz.md)
- [Gröbner test for an empty zero set](groebner-test-for-an-empty-zero-set.md)
- [Smooth points of a pole hypersurface are manifold points](smooth-points-are-manifold-points.md)

## Remarks

- Conversely, by [A zero of the reduced gradient is not a manifold point](zero-of-the-reduced-gradient-is-singular.md), if $V$ is a complex manifold near each of its points then $V$ is smooth.

## Sources

- R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*, expanded second edition, Cambridge Studies in Advanced Mathematics 212, Cambridge University Press (2024), <https://doi.org/10.1017/9781108874144>; read in the authors' copy <https://acsvproject.com/PemantleWilsonMelczer23.pdf>, printed page numbers, §8.2.1, the system (8.1) and the paragraph after it, pp. 242–243: if a Gröbner basis of $\langle\tilde Q,\tilde Q_{z_1},\ldots,\tilde Q_{z_d}\rangle$ contains $1$ then the set of non-manifold points is empty and $\mathcal V$ is everywhere a smooth manifold; §8.1, p. 240, for the Gröbner-basis criterion for $\mathbf V(I)=\varnothing$ and reduced Gröbner bases.
- S. Melczer, *An Invitation to Analytic Combinatorics: From One to Several Variables*, Texts and Monographs in Symbolic Computation, Springer (2021), <https://doi.org/10.1007/978-3-030-67080-1>; read in the author's submitted manuscript (September 2020) <https://melczer.ca/files/Melczer-SubmittedManuscript.pdf>, numbering of that version, Sec. 7.3.1, Definition 7.10 and the paragraph after it: the reduced Gröbner basis under a fixed monomial order is unique, and a Gröbner basis of $(f_1,\ldots,f_r)$ contains $1$ if and only if $f_1=\cdots=f_r=0$ has no solution in $\mathbb C^d$; Sec. 5.2, Definition 5.2.
