# Expected time bound for randomized roadmap motion planning

Consider a semialgebraic motion planning instance whose configuration space is described in $n$ real
coordinates, $C\subseteq\mathbb{R}^n$, as in §6.4.1. LaValle calls $n$ the dimension of $C$; when $C$ is
a lower-dimensional subset of $\mathbb{R}^n$, such as a set of rotation matrices, $n$ still counts the
coordinates. Let $m,d$ be the number and maximum total degree of the polynomials in
$\mathbb{Q}[x_1,\ldots,x_n]$ defining its obstacle region, including any polynomial constraints that cut
$C$ out of $\mathbb{R}^n$. The query asks whether a continuous path in free space joins two given
free configurations.

For each fixed input $I$, let $\omega$ denote the internal random choices of Canny's randomized
roadmap method and $T(I,\omega)$ its running time. The random perturbation puts the polynomials in
general position with probability one. For each $I$ the method is required to answer correctly with
probability one over $\omega$. No guarantee is claimed for every individual run.
LaValle gives the bound

$$
\mathbb{E}_{\omega}[T(I,\omega)] \le m^n (\lg m)\,d^{O(n^2)}.
$$

The bound holds in the worst case over inputs. It averages neither over query pairs nor over obstacle
regions, and it is not a time limit on every random run. The query calls for a yes or no answer,
not a parametrized trajectory.

**Conventions.** Use an explicit Boolean formula of rational polynomial tests with monomials written
out. Encode rational coefficients and query coordinates as binary numerator and denominator pairs.
The estimate displays dependence on $m,d,n$, not a bit-time bound uniform in the length of those pairs.
Here $\lg$ is base two. For the asymptotic expression use size bounds of at least two for $m,d$ and one
for $n$, including for zero or one polynomial and for constant polynomials.

**Parameters.** Here $m$ and $d$ are the polynomial count and maximum total degree of
[Input parameters for cylindrical algebraic decomposition in motion planning](cylindrical-decomposition-input-parameters.md),
for the family that also contains the constraints cutting $C$ out of $\mathbb{R}^n$.
The $n$ here is the coordinate count that page writes $N$, which can exceed $\dim C$.

## Depends on

- [Semi-algebraic motion planning queries](semialgebraic-motion-planning-queries.md)
- [Input parameters for cylindrical algebraic decomposition in motion planning](cylindrical-decomposition-input-parameters.md)
- [Configuration-space obstacle region](../configuration-spaces-for-motion-planning/c-obs.md)
- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)
- [Solvable path problem](../configuration-spaces-for-motion-planning/solvable.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Las Vegas and Monte Carlo algorithms](../../../randomized-algorithms/probabilistic-analysis-tools/las-vegas-and-monte-carlo-algorithms-in-machine-models.md) for the random running time on a fixed input, not the Las Vegas requirement of correctness on every run.
- [Almost everywhere](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/ae.md) for correctness outside a set of random choices of probability zero.

## Proof depends on

Section 6.5.3 states the expectation bound without giving its proof.

## Expansion

- Statement prerequisite: specify the randomized perturbation, its probability law and the cost model
  for the roadmap computation.
- Proof prerequisite: for each fixed input, show that the perturbed roadmap gives the correct
  path-existence answer with probability one and bound the expected cost of construction and query.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, author's web text dated
  2020-08-14, [§6.4.1](https://lavalle.pl/planning/node287.html) for the coordinates $C\subseteq\mathbb{R}^n$,
  [§6.4.3](https://lavalle.pl/planning/node298.html), paragraphs on general position with probability
  one under random perturbation and the path query via a boundary roadmap;
  [§6.5.3, general algorithms](https://lavalle.pl/planning/node306.html),
  first two paragraphs, for the parameters, randomized alternative, exponent and meaning of the expectation.
- For the roadmap method LaValle cites J. Canny, *Computing roadmaps of general semi-algebraic sets*,
  The Computer Journal 36(5) (1993), pp. 504–514 (not read; unverified), and J. F. Canny,
  *The Complexity of Robot Motion Planning*, MIT Press, 1988 (not read; unverified).
