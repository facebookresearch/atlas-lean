# Finite families of aperiodically trapped rays

For each integer $n \ge 1$, there is a finite family of pairwise disjoint two-sided segment mirrors in the plane, a point source off the mirrors, and $n$ distinct initial directions from that source whose rays are trapped aperiodically. In the model of Mitchell, Simon and Zhao, a ray travels in straight lines between specular reflections and terminates as degenerate if it hits a mirror endpoint. A trapped ray does not leave the convex hull of the mirrors; a ray trapped aperiodically reflects at infinitely many distinct mirror points. The $n$ constructed rays are nondegenerate.

The directions are chosen in the construction. The theorem neither prescribes them in advance nor specifies the total number of aperiodically trapped rays in the resulting configuration.

## Depends on

- [Convex hull of a finite planar point set](../../../../ComputerScience/computational-geometry/convex-hull-algorithms/convex-hull-of-a-finite-planar-point-set.md): the containment region is the hull of the mirror endpoints.
- [Reflection of a vector in a line](../../../euclidean-geometry/polygons/illumination-of-mirrored-rooms/reflect-in-line.md): the supporting line of each mirror gives the specular direction update.

## Proof depends on

For $n=1$, start with a chosen irrational-slope square billiard trajectory that misses the corners. Keep the top and bottom as mirrors. Replace each bounce at an absent vertical edge by an excursion to separate external mirrors: three reflections, horizontal–vertical–horizontal, return the ray to the exit point with the direction it would have after the vertical-edge bounce (Figures 1–2).

For the induction, choose a steeper direction from the same source that still gives a corner-avoiding aperiodic billiard trajectory in the square and passes through the gaps in the earlier mirror arrangement on leaving the square. Choose the height of the new outside horizontal mirrors sufficiently large that the new outside path surrounds the earlier arrangement: the new ray misses the old mirrors, and the new mirrors do not disturb the earlier rays (Figure 3).

## Expansion

The trajectory model must select the first forward mirror hit, distinguish relative-interior reflections from terminating endpoint contacts, and express containment along every flight and infinitely many distinct reflection points. The proof also needs the chosen corner-avoiding square trajectory, the three-reflection return with interior hits, and the disjointness and noninterference of the nested excursions.

## Sources

- Zachary Mitchell, Gregory Simon, and Xueying Zhao, [Trapping light rays aperiodically with mirrors](https://msp.org/involve/2012/5-1/involve-v5-n1-p02-s.pdf), *Involve* 5(1) (2012), 9–14. Section 1 gives the ray conventions; Theorem 2 is on p. 10, with proof on pp. 11–12. Theorem 1 and Figures 1–2 give the single-ray construction; Figure 3 illustrates the induction.
