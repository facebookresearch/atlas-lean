# Trapezoidal map of possibly crossing segments

Let $S$ be a finite set of segments in the plane, each given by two points $s_1, s_2$ and standing for the closed segment between them; nothing more is assumed. The *events* of $S$ are the endpoints of its segments and the points that lie on two distinct segments of $S$. The *vertical extension* from an event $e$ consists of the points $p$ of the closed unit square $[0,1]^2$ with $p_x = e_x$ such that no point $(p_x, y)$ with $y$ strictly between $e_y$ and $p_y$ lies on a segment of $S$ or on one of the lines $x = 0$, $x = 1$, $y = 0$, $y = 1$; the *walls* of $S$ are the union of the vertical extensions from all its events. The *free region* is the open square $(0,1)^2$ minus the segments of $S$ and the walls.

The *trapezoidal map* of $S$ consists of

- its *vertices*: the four corners of $[0,1]^2$, the events, and the wall points that lie on a segment of $S$ or on a horizontal side ($y = 0$ or $y = 1$) of the square;
- its *edges*: the connected components of the union of the boundary of $[0,1]^2$, the segments of $S$ and the walls, once the vertices are removed;
- its *faces*: the connected components of the free region.

These sets are defined for every finite $S$, without general position and without any claim on the shape of the faces.

## Sources

- *Computational Geometry*, lecture notes, ETH Zürich, autumn 2013, Chapter 10 (Trapezoidal maps), <https://ti.inf.ethz.ch/ew/courses/CG13/lecture/Chapter%2010.pdf>: Definition 10.1
