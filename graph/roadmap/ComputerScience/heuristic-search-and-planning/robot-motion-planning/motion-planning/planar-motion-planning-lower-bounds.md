# Lower bounds for planar motion planning and Sokoban

LaValle reports PSPACE-hardness for three different planning problems in the plane.
The first two concern continuous motion. The third is a discrete puzzle.

## Expansion

Give each lower bound its own decision problem, finite input encoding and reduction.

1. **Warehouseman's problem.** Move a finite collection of axis-aligned rectangles
   inside a rectangle by translations. Specify the initial and target arrangements,
   the contact convention and the encoding of dimensions and positions.
2. **Planar linkages.** Plan the motion of a chain of bodies in the plane. Specify
   the joints, obstacles, allowed contacts and query of the particular lower bound.
3. **Sokoban.** Specify the grid, legal moves and winning condition, with an encoding
   of the board and its initial contents.

## Depends on

- [Polynomial space for decision problems](../../../../TheoryOfComputation/complexity-classes/time-and-space-complexity-classes/pspace.md)
- [Polynomial-time many-one reduction](../../../../TheoryOfComputation/np-completeness/cook-levin/binary-encoding-of-cnf-formulas/poly-many-one-red.md)

## Sources

- S. M. LaValle, *Planning Algorithms*, Cambridge University Press, 2006,
  [§6.5.1, Figure 6.41](https://lavalle.pl/planning/node302.html#fig:warehouse)
  and [§6.5.1, second paragraph on motion planning lower bounds](https://lavalle.pl/planning/node303.html),
  for the rectangle model and the three lower bounds. That paragraph cites
  references 460 and 490 for planar chains and 255 for Sokoban.
- For the rectangles LaValle credits [reference 461](https://lavalle.pl/planning/node858.html#HopSchSha84):
  J. E. Hopcroft, J. T. Schwartz and M. Sharir, *On the complexity of motion planning
  for multiple independent objects: PSPACE-hardness of the 'warehouseman's problem'*,
  International Journal of Robotics Research 3(4), 1984, pp. 76–88 (not read; unverified).
