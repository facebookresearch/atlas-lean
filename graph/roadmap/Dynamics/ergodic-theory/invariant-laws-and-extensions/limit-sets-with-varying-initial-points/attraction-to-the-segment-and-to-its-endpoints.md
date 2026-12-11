# Attraction to the segment and to its endpoints

For the decoupled cubic flow let $L=[-1,1]\times\{0\}$. Define the basin of a set $S$ here by convergence of the distance to $S$:

$$
W^+(S)=\{p:\lim_{t\to\infty}\inf_{q\in S}\|\Phi(t,p)-q\|=0\}.
$$

Then $W^+(L)=\mathbb R^2$, whereas $W^+(\{(-1,0)\})=\{(x,y):x<0\}$ and $W^+(\{(1,0)\})=\{(x,y):x>0\}$. Initial points on the vertical axis thus approach the segment but not either endpoint.

## Depends on

- [Decoupled cubic flow in the plane](decoupled-cubic-flow-in-the-plane.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Proof depends on

- [Limits from fixed initial points in the cubic flow](limits-from-fixed-initial-points-in-the-cubic-flow.md)
- [The distance to a set is 1-Lipschitz](../../../../Topology/metric-spaces/distance-to-a-set.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=242), AMS Graduate Studies in Mathematics 140, §8.1, p. 231, example after (8.8), and p. 233, explicit half-plane basins of the two fixed points for (8.3).
