# Time bound for motion planning by cylindrical algebraic decomposition

Consider a semialgebraic motion planning instance whose configuration space is described in $n$ real
coordinates, $C\subseteq\mathbb{R}^n$, as in §6.4.1. LaValle calls $n$ the dimension of $C$; when $C$ is
a lower-dimensional subset of $\mathbb{R}^n$, such as a set of rotation matrices, $n$ still counts the
coordinates. Let $m$ count the polynomials in $\mathbb{Q}[x_1,\ldots,x_n]$ defining the obstacle region,
including any polynomial constraints that cut $C$ out of $\mathbb{R}^n$, and let $d$ be their maximum
total degree. The query consists of two free configurations. The planning task is to find a continuous
path in free space joining them or report that none exists. Cylindrical algebraic decomposition connects
the query points to a roadmap of cells and searches it.

For the whole motion planning algorithm, not just a search in a previously computed decomposition,
LaValle gives the time bound

$$
(md)^{O(1)^n}.
$$

That is, the exponent can be taken to be $c^n$ for some constant $c\ge 0$ independent of $m,d,n$.
This upper bound is polynomial in $m,d$ at fixed $n$ and doubly exponential in $n$.

**Conventions.** Use an explicit Boolean formula of rational polynomial tests, with monomials written
out and rational coefficients and query coordinates given by binary numerator and denominator pairs.
The coefficient bit length is part of the input but has no separate factor in this three-parameter
estimate. It is not a bit-time guarantee independent of the length of the data. For the asymptotic
formula only, use size bounds of at least two for $m,d$ and one for $n$, including for an empty
polynomial list or a list of constants.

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
- [Solution of a path problem](../configuration-spaces-for-motion-planning/is-solution.md)
- [Complete motion planner](../planner-completeness-notions/complete.md)

## Proof depends on

Section 6.5.3 gives the estimate but not the full time analysis.

## Expansion

- Statement prerequisite: specify the projection and lifting algorithm of §6.4.2 and the cost model
  for its polynomial operations.
- Proof prerequisite: account for the degrees and number of projection polynomials, lifting, cell
  adjacency and the final search within the total time bound.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, author's web text dated
  2020-08-14, [Formulation 4.1](https://lavalle.pl/planning/node160.html) and the
  [opening of §6.5.3](https://lavalle.pl/planning/node305.html) for the complete planning task,
  [§6.4.1](https://lavalle.pl/planning/node287.html) for the polynomial model,
  [§6.4.2, solving a motion planning problem](https://lavalle.pl/planning/node297.html) for the
  cell search, [§6.5.3, general algorithms](https://lavalle.pl/planning/node306.html), first
  paragraph, for the parameters and total time, and [footnote 6.10](https://lavalle.pl/planning/footnode.html#foot28945)
  for the constant in the exponent.
- LaValle attributes the application to J. T. Schwartz and M. Sharir, *On the “piano movers” problem.
  II. General techniques for computing topological properties of real algebraic manifolds*, Advances
  in Applied Mathematics 4(3) (1983), pp. 298–351 (not read; unverified).
