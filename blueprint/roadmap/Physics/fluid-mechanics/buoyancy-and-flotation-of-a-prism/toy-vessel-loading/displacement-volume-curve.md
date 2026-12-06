# Displaced volume as a function of draft

At a fixed hull orientation, a horizontal waterline cuts off a volume, not a mass. Recording that volume for each waterline height gives a hydrostatic curve for that orientation.

Fix a rigid watertight hull in a specified orientation. Measure height $z$ upward from a horizontal plane through the lowest point of its exterior. Use the volume enclosed by the exterior, including enclosed air, not just the volume of the material in its walls. For heights from $0$ to $H>0$ (the top of the hull), let $A:[0,H]\to[0,\infty)$ give the horizontal cross-sectional area of this enclosed region at each height. Assume $A$ is piecewise continuous on a finite partition. The input to the curve is the area profile and an admissible waterline height $t\in[0,H]$; its output is a volume in cubic length units:

$$
V(t)=\int_0^t A(z)\,dz.
$$

## Reading the curve

Read this as stacking thin horizontal slices: a slice's volume is approximated by its area times its thickness. For the upright, level rectangular toy hull of length $L>0$, beam (width) $B>0$ and height $H>0$, the formula is $V(t)=LBt$ **only for $0\le t\le H$**, from the bottom to the top. In particular $V(0)=0$ and $V(H)=LBH$. Raising the waterline farther cannot displace more than the full exterior volume; such heights are not inputs to this curve. The graph has draft on its horizontal axis and volume on its vertical axis. The waterline is a geometric input here; this curve alone does not select the draft at which the hull floats.

## Depends on

None.

## Proof depends on

None.

## Sources

- G. Strang and E. Herman, *Calculus Volume 2*, [§2.2, “Determining Volumes by Slicing,” the slicing formula and the constant-cross-section case](https://openstax.org/books/calculus-volume-2/pages/2-2-determining-volumes-by-slicing). Here the slices are horizontal and the upper integration limit is the waterline.
