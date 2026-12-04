# Lie subalgebras give involutive left-invariant distributions

Let $\mathcal E$ be a topos with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$. Fix an openness
notion with formally étale open inclusions, as in Kock's definition of manifolds.
All identities are uniform in generalized elements and parameters.

Let $G$ be a manifold group with a monic embedding in the units of an
associative unital KL algebra. Let $U\subseteq T_eG$ be a finite locally
free complemented submodule closed under the Lie bracket. Put
$S=\log_e^{-1}(D(U))$ and define the left-invariant distribution by
$x\approx y$ if $x^{-1}y\in S$. Then this distribution is involutive.

For mutual neighbours $b,c\in S$, commutator preservation gives
$\log_e\{b,c\}=[\log_e b,\log_e c]\in U$. The commutator is a first neighbour
of $e$, so it belongs to $S$. Linearity and the first-neighbourhood product
formula imply closure of $S$ under multiplication of mutual neighbours;
Proposition 6.9.1 therefore gives involutivity.

If the Frobenius postulate and the connected-leaf hypotheses used by Kock
are additionally assumed, there is a unique maximal connected subgroup
$H\subseteq G$ with $H\cap M_1(e)=S$: the integral leaf through $e$.
KL axioms alone do not assert existence of such leaves.

## Depends on

- [Left-invariant distributions on a group](left-invariant-distribution.md)
- [T_e G is a Lie algebra](../groups-and-their-lie-algebras/lie-algebra-axioms.md)
- [The Frobenius theorem](../../connections-and-metric-geometry/distributions-and-the-frobenius-theorem/frobenius-theorem.md)

## Proof depends on

- [The first neighbourhood of the unit of a group](../groups-and-their-lie-algebras/infinitesimal-structure-of-a-group.md)
- [Group-valued and Lie-algebra-valued forms](../group-valued-forms/group-vs-lie-algebra-valued-forms.md)

## Sources

- A. Kock, *Synthetic Geometry of Manifolds*, Cambridge Tracts in Mathematics
  180, Cambridge University Press, 2010, Theorem 6.6.1, Proposition 6.9.1, Theorems 6.9.2–6.9.3 and their Frobenius hypothesis.
  [Author's final beta](https://users-math.au.dk/kock/SGM-final.pdf).
  Numbering checked in the August 2009 beta; printed numbering remains to verify.
