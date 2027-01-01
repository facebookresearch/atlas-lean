# Independent central corners exhaust the unit

Let $N$ be a $\mathrm{II}_1$ factor with separable predual and normalized
trace $\tau$. Fix a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$.
Form the tracial ultrapower $N^{\mathcal U}$ using
$\|x\|_2=\tau(x^*x)^{1/2}$, and let $C=N'\cap N^{\mathcal U}$ be the
commutant of the diagonal copy of $N$.

Suppose $C$ is noncommutative, that is, $ab\ne ba$ for some $a,b\in C$.
Then there is an injective unital $*$-homomorphism $M_2(\mathbb C)\to C$
from the algebra of two by two complex matrices. In matrix units this means
that there are $e_{ij}\in C$ for $i,j\in\{1,2\}$ satisfying, for all
$i,j,k,l\in\{1,2\}$,

$$
e_{ij}^*=e_{ji},\qquad e_{ij}e_{kl}=\delta_{jk}e_{il},\qquad e_{11}+e_{22}=1.
$$

Here $\delta_{jk}$ is $1$ for $j=k$ and $0$ otherwise. The unit is that of
$N^{\mathcal U}$, not just the support of a nonzero corner.

## Depends on

- [Central-sequence algebra](central-sequence-algebra.md)
- [Tracial ultrapower and its trace](tracial-ultrapower.md)

## Proof depends on

- The tracial ultrapower is a von Neumann algebra with faithful normal trace. Its diagonal relative commutant is a von Neumann subalgebra.
- [Spectral theorem for bounded self-adjoint operators](../../../../operator-theory/spectral-theory/spectral-theorem-for-bounded-self-adjoint-operat/bounded-self-adjoint-spectral-multiplica.md) and [polar decomposition](../../../../operator-theory/spectral-theory/spectral-measures-and-integrals/polar-decomposition-of-closed-operators.md), including closure of a von Neumann algebra under spectral projections and polar parts.
- [Weak-star compactness of bounded closed balls in a dual space](../../../../banach-spaces/duality-and-weak-topologies/banach-alaoglu-theorem/banach-alaoglu-bourbaki.md) and separate [ultraweak](../ultraweak-operator-topology.md) continuity of multiplication.
- Separability of the operator-norm unit ball in the [trace two-norm](../trace-two-norm-topology.md) for a separable predual.
- [Suprema of projections](../tracial-group-factor-rigidity/projection-suprema.md) and strong sums on orthogonal supports.

## Expansion

Separate the construction of a nonzero matrix corner from exhaustion of the
unit. Reindexing must preserve the matrix relations and control commutation
and trace splitting against the earlier, varying representatives.

## Sources

- Ilijas Farah, Bradd Hart, and David Sherman, [Model theory of operator algebras III: Elementary equivalence and $\mathrm{II}_1$ factors](https://arxiv.org/html/1111.0998v1), *Bulletin of the London Mathematical Society* 46 (2014), arXiv:1111.0998v1 (2011), Section 3.2.3, Proposition 3.9(4)–(6) and the attribution to McDuff in its proof (not read; unverified), for the central-sequence conventions. The unital embedding is derived here.
