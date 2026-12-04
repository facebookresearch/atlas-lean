# The Lie algebra of a microlinear group

Let $\mathcal E$ be a topos with a commutative ring object $R$ satisfying the
generalized Kock–Lawvere axiom for infinitesimal spaces cut out of $D_k(n)$
by finitely many polynomial equations. Put $D=\{d\in R:d^2=0\}$. All
constructions and identities are internal and uniform in parameters.

For a microlinear group $G$, the underlying module of its Lie algebra is
$$
\mathfrak g=T_eG=\{\xi:D\to G\mid\xi(0)=e\}.
$$
The zero vector is constant at $e$ and $(r\xi)(d)=\xi(rd)$. Addition is
$(\xi+\eta)(d)=\tau(d,d)$, where $\tau:D(2)\to G$ is the unique extension of
$\xi$ and $\eta$ along the two axes and
$D(2)=\{(d_1,d_2):d_1^2=d_2^2=d_1d_2=0\}$.

With ordinary group multiplication, fix the bracket convention
$$
[\xi,\eta](d_1d_2)
=\xi(d_1)\eta(d_2)\xi(d_1)^{-1}\eta(d_2)^{-1}.
$$
The commutator is constant at $e$ on both axes of $D\times D$; microlinearity
supplies the unique factorization through $d_1d_2:D\times D\to D$. This is
a morphism $\mathfrak g\times\mathfrak g\to\mathfrak g$, not only an operation
on global points. No global exponential map is asserted.

## Depends on

- [Microlinear groups](microlinear-group.md)
- [Tangent spaces of an infinitesimally linear object are modules](../../microlinearity-and-tangent-bundles/tangent-bundles/tangent-spaces-are-modules.md)
- [Property W](../../microlinearity-and-tangent-bundles/infinitesimally-linear-and-microlinear-objects/property-w.md)

## Proof depends on


## Sources

- I. Moerdijk and G. E. Reyes, *Models for Smooth Infinitesimal Analysis*,
  Springer, 1991, §V.1, Propositions 1.3–1.4 and the construction in Theorem 1.6; its opposite commutator convention gives the negative bracket.
  [DOI](https://doi.org/10.1007/978-1-4757-4143-8).
- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, §4.9, equation (4.9.3), for the displayed bracket order.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
