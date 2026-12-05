# Displaced volume as a function of draft

At a fixed hull orientation, a horizontal waterline cuts off a volume, not a mass. Recording that volume for each waterline height gives a hydrostatic curve for that orientation.

Fix a rigid watertight hull in a specified orientation. Measure height $z$ upward from a horizontal plane through the lowest point of its exterior. Use the volume enclosed by the exterior, including enclosed air, not just the volume of the material in its walls. For heights from $0$ to $H>0$, let $A(z)$ be the area of the horizontal section of this enclosed region. Assume $A$ is nonnegative and piecewise continuous. For a horizontal water surface at height $t$ with $0\le t\le H$, the displaced-volume curve is

$$
V(t)=\int_0^t A(z)\,dz.
$$

## Reading the curve

Read this as stacking thin horizontal slices: a slice's volume is approximated by its area times its thickness. On the upright, level rectangular toy hull of length $L>0$ and beam (width) $B>0$, the slices have constant area $LB$ and $V(t)=LBt$. The graph has draft on its horizontal axis and volume on its vertical axis. The waterline is a geometric input here; this curve alone does not select the draft at which the hull floats.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Strang and E. Herman, *Calculus Volume 2*, [§2.2, “Determining Volumes by Slicing,” the slicing formula and the constant-cross-section case](https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing). Here the slices are horizontal and the upper integration limit is the waterline.
