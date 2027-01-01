# The joint circle law of countably many eigenfunctions

Let $T:X\to X$ be an ergodic measure-preserving map on a probability space $(X,\mu)$.
For each $j$ in a countable set $J$, let $f_j$ be a unit vector in $L^2(\mu;\mathbb C)$
with $f_j\circ T=\lambda_j f_j$ almost everywhere, where $\lambda_j\in\mathbb C$.
Write $\mathbb S^1=\{z\in\mathbb C:|z|=1\}$ and give $(\mathbb S^1)^J$ the product
of the Borel σ-algebras.

Each $\lambda_j$ belongs to $\mathbb S^1$, and the $f_j$ have measurable circle-valued
representatives $q_j$. For any such choice define

$$
Q:X\to(\mathbb S^1)^J,\quad Q(x)=(q_j(x))_{j\in J},\qquad
R:(\mathbb S^1)^J\to(\mathbb S^1)^J,\quad R(z)=(\lambda_j z_j)_{j\in J}.
$$

Then $Q$ is measurable, $Q\circ T=R\circ Q$ almost everywhere, and the joint law
$\nu=Q_*\mu$ is an $R$-invariant probability measure for which $R$ is ergodic.
This is a factor with the image law, not a claim that $Q$ is pointwise surjective.
For $J=\varnothing$ the target is a singleton.

The coordinates need not be independent. For $T(z)=e^{2\pi i\alpha}z$ with
$\alpha\in\mathbb R\setminus\mathbb Q$ on the circle with Haar probability $m$,
the eigenfunctions $z\mapsto z$ and $z\mapsto z^2$ both have law $m$. Their joint law
gives the graph $\{(z,z^2):z\in\mathbb S^1\}$ mass one, whereas $m\times m$ gives it
mass zero.

## Depends on

- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Ergodicity via invariant sets modulo null sets](../../ergodic-transformations/invariant-sets-modulo-null-sets.md)
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): take $p=2$ and complex values.
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Pushforward of a measure](../../../../MeasureTheory/measures/measures-and-countable-additivity/pushforward-measures/transporting-a-measure-along-a-function.md)
- [Haar measure](../../../../MeasureTheory/haar-measure/is-haar-measure.md)

## Proof depends on

- [Modulus of normalized eigenfunctions of an ergodic map](modulus-of-normalized-eigenfunctions-of-an-ergodic-map.md)
- [Preimages under nonsingular maps preserve equality almost everywhere](../../nonsingular-transformations/nonsingular-preimages-preserve-ae-equality.md)
- [Ergodicity of a circle rotation](../../ergodicity-of-circle-maps/ergodicity-of-a-circle-rotation.md): use the circle of period one.
- [Regularity of locally finite measures on σ-compact pseudometrizable spaces](../../../../MeasureTheory/measures/regular-measures/outer-regularity-of-lebesgue-measure/of-sigma-compact-space-of-is-locally-finite-measure.md): apply this on the circle.
- [Uniqueness of regular left-invariant measures up to a scalar](../../../../MeasureTheory/haar-measure/existence-and-uniqueness-of-haar-measure/is-mul-left-invariant-eq-smul-of-regular.md)
- [Borel σ-algebra of a countable product](../../../../MeasureTheory/measurable-spaces/borel-algebras-and-continuous-maps/borel-sets-of-countable-products/pi-borel-space.md)
- [Product measure by vertical sections](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)

## Sources

- F. Paulin, [*Introduction à la théorie ergodique et aux systèmes dynamiques topologiques et différentiables*](https://www.imo.universite-paris-saclay.fr/~frederic.paulin/notescours/cours_TheoErgSysDynM2.pdf), M2 lecture notes, Université Paris-Saclay, 2026–27, E.53(1–5), pp. 166–167 and 174–175 (not read; unverified), for the coordinate map of a family of eigenfunctions.

The main result is derived here.
