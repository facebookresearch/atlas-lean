# Deterministic time bound for Canny's roadmap algorithm

In semialgebraic motion planning, let the configuration space be described in $n$ real coordinates,
$C\subseteq\mathbb{R}^n$, as in §6.4.1. LaValle calls $n$ the dimension of $C$; when $C$ is a
lower-dimensional subset of $\mathbb{R}^n$, such as a set of rotation matrices, $n$ still counts the
coordinates. Let $m$ polynomials in $\mathbb{Q}[x_1,\ldots,x_n]$ of maximum total degree $d$ define the
obstacle region, including any polynomial constraints that cut $C$ out of $\mathbb{R}^n$. Given two free
configurations, Canny's roadmap algorithm decides whether a continuous path in free space connects them.
With deterministic perturbation to obtain general position, LaValle gives the running time bound

$$
m^n (\lg m)\,d^{O(n^4)}.
$$

This bound is singly exponential in $n$. The decision concerns a path in free space even though the
roadmap can lie on its boundary. It does not require returning a parametrization of the roadmap curves.

**Conventions.** Use an explicit Boolean formula of rational polynomial tests with monomials written
out. Encode rational coefficients and query coordinates as binary numerator and denominator pairs.
The estimate displays dependence on $m,d,n$, not a bit-time bound uniform in the length of those pairs.
Here $\lg$ is base two. In the asymptotic expression take $m,d$ at least two and $n$ at least one as
size bounds, so an empty or singleton list or constant polynomials do not give a zero time bound.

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

## Proof depends on

Section 6.4.3 outlines the connectivity argument. Section 6.5.3 states the time bound without deriving it.

## Expansion

- Statement prerequisite: specify the recursive roadmap construction with deterministic perturbation
  and the costs charged for its algebraic operations.
- Proof prerequisite: give the connectivity and linking guarantees for the recursive pieces and bound
  the cost of obtaining general position and constructing and searching the roadmap.

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, author's web text dated
  2020-08-14, [§6.4.1](https://lavalle.pl/planning/node287.html) for the coordinates $C\subseteq\mathbb{R}^n$,
  [§6.4.3](https://lavalle.pl/planning/node298.html), opening discussion of perturbation
  and boundary roadmaps and closing discussion of linking, for the decision and its distinction from
  parametrization; [§6.5.3, general algorithms](https://lavalle.pl/planning/node306.html), first two
  paragraphs, for the parameters, deterministic perturbation and running time.
- For the roadmap method LaValle cites J. Canny, *Computing roadmaps of general semi-algebraic sets*,
  The Computer Journal 36(5) (1993), pp. 504–514 (not read; unverified), and J. F. Canny,
  *The Complexity of Robot Motion Planning*, MIT Press, 1988 (not read; unverified).
