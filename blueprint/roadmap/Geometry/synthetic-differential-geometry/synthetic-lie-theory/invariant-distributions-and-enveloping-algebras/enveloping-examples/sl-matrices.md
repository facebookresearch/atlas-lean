# The special linear group in a matrix KL algebra

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

For $n\ge1$, $SL(n,R)=\{g\in GL(n,R):\det g=1\}$ is enveloped by $M_n(R)$.
Its tangent module is the trace-zero matrices, with commutator bracket.
The first-order determinant identity $\det(1+dX)=1+d\operatorname{tr}(X)$
gives the tangent condition. This Lie submodule need not be an associative
subalgebra.
As the equalizer of $\det$ and the constant $1$ on $GL(n,R)$ to $R$,
$SL(n,R)$ is infinitesimally linear and has Property W: both objects have
those properties and they are closed under equalizers. A tangent vector at
$1$ is $d\mapsto1+dX$ in the finite-free KL module $M_n(R)$; it lies in
$SL(n,R)$ exactly when $\operatorname{tr}X=0$. For two such vectors, $d_1X$
and $d_2Y$ are neighbours of zero, and
$\{1+d_1X,1+d_2Y\}=1+d_1d_2(XY-YX)$ in the associative algebra.
Property W then identifies the tangent bracket with the matrix commutator.
No manifold chart for $SL(n,R)$ is used.

## Depends on

- [Matrix KL algebras](matrix-kl-algebra.md)
- [The general linear group in a matrix KL algebra](gl-matrices.md)
- [The Lie algebra of a microlinear group](../../groups-and-their-lie-algebras/lie-algebra-of-a-group.md)
- [The line has Property W](../../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/the-line-has-property-w.md)
- [The line is infinitesimally linear](../../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/the-line-is-infinitesimally-linear.md)
- [Finite limits and exponentials of infinitesimally linear objects](../../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/closure-of-infinitesimally-linear-objects.md)
- [Finite limits and exponentials of objects with Property W](../../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/closure-of-objects-with-property-w.md)
- [Enveloping KL algebras of groups](../../groups-and-their-lie-algebras/enveloping-kl-algebra.md)

## Proof depends on

- [Neighbours of zero in an associative algebra](../../groups-and-their-lie-algebras/neighbours-of-zero-in-an-algebra.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics 180,
  Cambridge University Press, 2010, §6.10 (‘Examples of enveloping algebras and enveloping algebra bundles’);
  the treatment of special linear group in a matrix kl algebra.
  [Publisher](https://doi.org/10.1017/CBO9780511691690).

- Related published source: Anders Kock, *Combinatorics of curvature, and the Bianchi identity*,
  Theory and Applications of Categories 2(7) (1996), 69–89, §2, Proposition 2.1 (finite-dimensional $GL(V)$).
  [Published article](https://users-math.au.dk/kock/CCBI.pdf).
  Related finite-dimensional Lie-group or vector-bundle case, not a general KL envelope.

- Related draft pointer: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf),
  Example 6.10.2. These are locators in that beta, not in the printed edition.
