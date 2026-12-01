# Tangent space of the kernel of a quotient of abelian varieties

Let $B$ be an [abelian variety](../../abelian-varieties/abelian-schemes/abelian-scheme.md) over $\mathbb{C}$, $C$ an abelian subvariety of $B$, and
$(A, \nu)$ a [quotient](../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md) of $B$ by $C$, so that $C = \mathrm{Ker}(\nu)$. Identify the
tangent space $Y_C$ of $C$ at the origin with its image in $Y_B$ under the differential of the inclusion, and use
the notation of [holomorphic $1$-forms and tangent spaces](forms-and-differentials-at-the-origin.md). Then

$$Y_C = \{ v \in Y_B \mid (u, v)_B = 0 \text{ for all } u \in \delta\nu(D_A) \}.$$

This is Shimura's (1.2).

## Depends on

- [Holomorphic $1$-forms and tangent space of a complex abelian variety](forms-and-differentials-at-the-origin.md)
- [Quotient of an abelian variety by an abelian subvariety](../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md)
- [Abelian scheme](../../abelian-varieties/abelian-schemes/abelian-scheme.md)

## Proof depends on

- [Perfectness of the evaluation pairing](invariant-forms-and-evaluation.md)
- [Adjointness of pullback and differential](pullback-and-composition.md)
- [Surjectivity of the differential of a surjective homomorphism](surjections-and-pullback.md)
- [Quotient of an abelian variety by an abelian subvariety](../../abelian-varieties/rigidity-line-bundles-and-duality/quotient-by-an-abelian-subvariety.md), for $C = \mathrm{Ker}(\nu)$ with $\nu$ surjective
- [Tangent spaces of an abelian subvariety and of the quotient](one-forms-and-hecke-operators-steps/tangent-spaces-of-an-abelian-subvariety-and-the-quotient.md),
  for the exact sequence $0 \to Y_C \to Y_B \to Y_A \to 0$, so that $Y_C = \mathrm{Ker}(d\nu)$

## Proof sketch

For $v \in Y_B$, the adjointness of pullback and differential, Shimura's (1.1), gives
$(\delta\nu\, u, v)_B = (u, d\nu\, v)_A$ for all $u \in D_A$, and as $( \ , \ )_A$ is perfect, $v$ is orthogonal to
$\delta\nu(D_A)$ if and only if $d\nu\, v = 0$. So the right-hand side of (1.2) is the kernel of $d\nu$, which is $Y_C$ by the
exact sequence $0 \to Y_C \to Y_B \to Y_A$.

## Sources

- G. Shimura, *On the factors of the jacobian variety of a modular function field*, J. Math. Soc.
  Japan 25 (1973), 523–544, <https://doi.org/10.2969/jmsj/02530523>: §1, p. 525, (1.2) and the definition of a quotient just before it.
- A. Huber and G. Wüstholz, *Transcendence and Linear Relations of 1-Periods*, Cambridge Tracts in Mathematics 227,
  Cambridge University Press, 2022; read in the authors' version,
  <http://home.mathematik.uni-freiburg.de/arithgeom/preprints/huber-einsmotive.pdf>: §6.1, p. 44, proof of Theorem 6.2
  (over $\overline{\mathbb{Q}}$: the invariant $1$-forms on $G$ that vanish on the Lie algebra of a connected subgroup $H$
  are exactly the pull-backs from $G/H$); Appendix C.2, p. 207 (the same as exactness, over fields including $\mathbb{C}$).
- J. S. Milne, *Algebraic Groups: The Theory of Group Schemes of Finite Type over a Field*, version 2.00, 2015,
  <http://www.jmilne.org/math/CourseNotes/iAG200.pdf>: Chapter 1, p. 29, proof of Proposition 1.49, and 12.12, p. 186
  (the tangent space of the kernel of a homomorphism is the kernel of the map on tangent spaces).
