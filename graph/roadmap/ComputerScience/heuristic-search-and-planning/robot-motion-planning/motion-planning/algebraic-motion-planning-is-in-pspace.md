# Algebraic motion planning is in PSPACE

Consider the general motion planning problem for a semialgebraic robot and obstacles in the plane or in
three-dimensional space. The robot may have several links. In configuration space $C$, let $C_{\mathrm{obs}}$
be the obstacle region and put $F=C\setminus C_{\mathrm{obs}}$. The input gives polynomial constraints
with rational coefficients and two configurations $q_I,q_G\in F$, not necessarily distinct.

Deciding whether there is a continuous path $\gamma:[0,1]\to F$ with $\gamma(0)=q_I$ and
$\gamma(1)=q_G$ is in PSPACE, with no fixed bound on the dimension of $C$. A deterministic machine
can decide the question in space polynomial in the length of the whole input, including the coefficient
bits. The output here is a bit, not a description of $\gamma$.

**Encoding convention.** Use a delimited binary encoding of the dimension, the Boolean formula for the
obstacle region, any constraints specifying $C$, and the two coordinate lists. Write polynomials as sums
of monomials, each a product of variable factors in which a power $x^k$ appears as $k$ factors $x$, and
rationals (coefficients and query coordinates) as signed binary numerators and positive binary
denominators. Reject malformed inputs and pairs outside $F\times F$. These representation choices fix the
convention here, not a particular syntax prescribed by LaValle.

## Depends on

- [Semi-algebraic motion planning queries](semialgebraic-motion-planning-queries.md)
- [Binary inputs for motion planning](binary-inputs-for-motion-planning.md)
- [Configuration-space obstacle region](../configuration-spaces-for-motion-planning/c-obs.md)
- [Free configuration space](../configuration-spaces-for-motion-planning/c-free.md)
- [Solvable path problem](../configuration-spaces-for-motion-planning/solvable.md)
- [Decision problems](../../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/decision-problem.md)
- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial space on multi-tape machines](../../../../TheoryOfComputation/complexity-classes/machine-models-and-simulation-overheads/time-and-space-classes-on-multi-tape-machines/pspace.md)

## Proof depends on

LaValle states the space bound without its proof in §6.5.1.

## Expansion

- Proof prerequisite: give the polynomial-space connectivity test and its storage analysis for the
  encoded rational polynomial constraints, accounting for intermediate bit lengths.

## Remarks

The source's claims beyond the statement above. In §6.5.1 LaValle combines this upper bound with
Reif's hardness result for linked polyhedral bodies to classify the general decision problem as
PSPACE-complete.

## Related topics

- [Time bound for motion planning by cylindrical algebraic decomposition](time-bound-for-motion-planning-by-cylindrical-algebraic-decomposition.md)
- [Deterministic time bound for Canny's roadmap algorithm](deterministic-time-bound-for-cannys-roadmap-algorithm.md)
- [Expected time bound for randomized roadmap motion planning](expected-time-bound-for-randomized-roadmap-motion-planning.md)

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006, author's web text dated
  2020-08-14, [Formulation 4.1](https://lavalle.pl/planning/node160.html) for the free endpoints and
  path, [§6.4.1](https://lavalle.pl/planning/node287.html) for rational constraints,
  [§6.5.1, opening paragraph](https://lavalle.pl/planning/node300.html) for the binary decision model,
  and [§6.5.1, lower bounds for motion planning](https://lavalle.pl/planning/node303.html), first and
  third paragraphs, for membership, completeness and the role of the encoding.
- LaValle credits membership to J. F. Canny, *The Complexity of Robot Motion Planning*, MIT Press,
  1988 (not read; unverified). For hardness LaValle cites J. H. Reif, *Complexity of the mover's problem
  and generalizations*, IEEE Symposium on Foundations of Computer Science, 1979, pp. 421–427 (not read; unverified).
