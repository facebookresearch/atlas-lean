# Kinetic tournament for affine trajectories

Let $n\geq 1$ points have distinct trajectories $y_i(t)=a_i t+b_i$ on $t\geq t_0$, with no flight-plan updates. Order the points at time $t$ by the pair $(y_i(t),a_i)$, larger first. Thus a tie in value goes to the point that is higher immediately to the right of the tie. Assume that distinct unordered pairs have distinct crossing times after $t_0$, whenever they cross. The state at $t_0$ is initialized using the same order.

A kinetic tournament is a full binary tree with one point per leaf, built by splitting each group into two groups whose sizes differ by at most one. A leaf stores its point; an internal node stores the larger of the points stored at its children. At each internal node there is one comparison certificate: the child winner chosen by the node precedes the other child winner in the above order. It has a scheduled failure if these two trajectories cross at a time strictly after the last update of the comparison; otherwise the certificate is still present, but has no finite failure time. The event queue records the finite times, with one current entry per certificate that has one. A change in a child winner replaces the comparison at its parent, even if the parent's stored winner does not change.

A root-winner change means a change of the point's identity, not a change in the numerical value of the maximum as time passes. When $n=1$ the tree is just the leaf and has no comparison or scheduled event.

## Depends on

- [Kinetic data structures: certificates, events and performance criteria](kinetic-data-structure-certificates-and-performance-criteria.md)

## Sources

- L. J. Guibas, "Kinetic data structures: a state of the art report", §5, "An example KDS". <https://doi.org/10.1201/9781439863886-22>
- [J. Erickson, *CS 573: Topics in Algorithms: Advanced Data Structures*, Lecture 11, scribed by Tracy Grauman (Spring 2006)](https://jeffe.cs.illinois.edu/teaching/datastructures/2006/notes/11-kineticds.pdf), §11.3.2, on the balanced comparison tournament and the faster-growing child taking over immediately after a tie.
