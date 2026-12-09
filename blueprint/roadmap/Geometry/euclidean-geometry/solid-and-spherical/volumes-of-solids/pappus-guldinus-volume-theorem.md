# Pappus's centroid theorem for volumes

Let $0 < a < b$ and let $f, g : [a,b] \to \mathbb{R}$ be continuous functions with $g(x) \le f(x)$ for every $x \in [a,b]$. Consider the plane region

$$
F = \{(x,z) \in \mathbb{R}^2 : a \le x \le b,\ g(x) \le z \le f(x)\},
\qquad A = \int_a^b (f(x)-g(x))\,dx.
$$

Here $A$ is the area of $F$; assume $A > 0$. The distance from its constant-density centroid to the $z$-axis is

$$
\bar{x} = \frac{1}{A}\int_a^b x(f(x)-g(x))\,dx.
$$

Let $S = \{(x\cos\theta,x\sin\theta,z) : (x,z)\in F,\ \theta\in\mathbb{R}\}$ be the solid obtained by revolving $F$ about the $z$-axis. The axis does not intersect $F$. Then

$$
\operatorname{vol}(S) = 2\pi\bar{x}A,
$$

the area of the region multiplied by the distance traveled by its centroid. This is the continuous two-graph form of Pappus's volume theorem. All areas, moments and volumes here are finite.

For example, a closed disc of radius $r>0$ with center $(R,z_0)$, where $R>r$, is such a region on $[R-r,R+r]$, bounded by $f(x)=z_0+\sqrt{r^2-(x-R)^2}$ and $g(x)=z_0-\sqrt{r^2-(x-R)^2}$. Its area is $\pi r^2$, its centroid has distance $R$ from the axis, and the resulting solid torus has volume $2\pi^2Rr^2$.

## Proof sketch

The method of cylindrical shells gives $\operatorname{vol}(S)=2\pi\int_a^b x(f(x)-g(x))\,dx$. Substituting the displayed formula for $\bar{x}$ gives $2\pi\bar{x}A$. This is the proof given for a region between two graphs in the cited textbook.

## Depends on

None. The region, solid of revolution, area and centroid coordinate are specified in the statement.

## Proof depends on

None among the blueprint pages. The proof uses the cylindrical-shell formula from the cited textbook.

## Sources

- Gilbert Strang and Edwin "Jed" Herman, [*Calculus Volume 2*](https://openstax.org/books/calculus-volume-2/pages/2-6-moments-and-centers-of-mass), OpenStax, 2016, §2.6, Theorem 2.14 (Theorem of Pappus for Volume) and its proof for a region between two graphs over an interval, rotated about a disjoint coordinate axis. The statement here follows that continuous two-graph case, not an arbitrary measurable region. Example 2.34 applies the theorem to a disc of radius $2$ centered at distance $4$ from the axis and obtains $32\pi^2$. Exercise 293 of §2.6 (Answer Key, Chapter 2: volume $2\pi^2a^2(b+a)$ for a disc of radius $a$ whose left end is at $x=b>0$, rotated about the $y$-axis) gives the general torus example; with $r=a$ and $R=a+b$ this is $2\pi^2Rr^2$.
