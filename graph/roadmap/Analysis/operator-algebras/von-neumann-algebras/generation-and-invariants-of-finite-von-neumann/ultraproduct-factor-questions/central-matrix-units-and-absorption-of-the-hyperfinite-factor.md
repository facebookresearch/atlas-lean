# Central matrix units and absorption of the hyperfinite factor

Let $N$ be a $\mathrm{II}_1$ factor with separable predual and normalized
trace $\tau$. Fix a nonprincipal ultrafilter $\mathcal U$ on $\mathbb N$.
Let $C=N'\cap N^{\mathcal U}$ be the commutant of the diagonal copy of $N$
in its tracial ultrapower, formed with $\|x\|_2=\tau(x^*x)^{1/2}$.
Let $R$ be the separable hyperfinite $\mathrm{II}_1$ factor, and write
$\overline\otimes$ for the spatial von Neumann algebra tensor product.

There is an injective unital $*$-homomorphism from the algebra
$M_2(\mathbb C)$ of two by two complex matrices into $C$ if and only if
there is a von Neumann algebra isomorphism

$$
N\cong N\overline\otimes R.
$$

In particular, absorption implies that some $a,b\in C$ satisfy $ab\ne ba$.
The commutation condition on the matrix units refers to the diagonal $N$,
not to the whole ultrapower.

## Depends on

- [Central-sequence algebra](central-sequence-algebra.md)
- [Tracial ultrapower](tracial-ultrapower.md)
- [Conventions for the hyperfinite factor and spatial tensor products](tracial-ultraproduct-conventions.md)

## Proof depends on

- [Independent central corners exhaust the unit](independent-central-corners-exhaust-the-unit.md)
- [Tracial defect criterion for finite-set McDuffness](finite-set-mcduff-sentence-criterion.md) and its [matrix-unit perturbation](approximate-off-diagonal-matrix-unit.md). The finite-factor comparison input is that equal-trace projections are equivalent by a partial isometry, with subprojections of every smaller trace in a $\mathrm{II}_1$ factor.
- The infinite tensor product model of $R$ with normalized traces on the $M_2(\mathbb C)$ factors and [finite-dimensional](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md) initial tensor blocks.
- [Kaplansky density](../../kaplansky-density-theorem/kaplansky-density-theorem.md) and [trace-preserving conditional expectation](../trace-preserving-conditional-expectation.md).
- [Trace two-norm topology on the unit ball](../trace-two-norm-topology.md) and [closure of the tracial standard representation](../tracial-standard-representation.md). Separable preduals give countable dense sets in these balls.
- [Uniqueness of the normalized trace of a finite factor](../finite-factor-trace.md) and [normality of isomorphisms](../tracial-group-factor-rigidity/normality-of-isomorphisms.md).

## Expansion

For absorption, control both convergence on the source ball and approximation
of a dense subset of the target ball by conjugates of the inclusion. For the
converse, use noncommuting matrices in the tail tensor factors.

## Sources

- Ilijas Farah, Bradd Hart, and David Sherman, [Model theory of operator algebras III: Elementary equivalence and $\mathrm{II}_1$ factors](https://arxiv.org/html/1111.0998v1), *Bulletin of the London Mathematical Society* 46 (2014), arXiv:1111.0998v1 (2011), Section 3.2.3, Proposition 3.9(4)–(6) and the attribution to McDuff in its proof (not read; unverified), for the tensor-absorption conventions. The equivalence is derived here.
