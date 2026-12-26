# A Hilbert midpoint bound and the flat faces of two planar unit balls

Let $x,y$ belong to the closed unit ball of a real or complex Hilbert space. For $0<\varepsilon\le 2$ set

$$\delta(\varepsilon)=1-\sqrt{1-\varepsilon^2/4}.$$

If $\|(x+y)/2\|\ge1-\delta(\varepsilon)$, then $\|x-y\|\le\varepsilon$. In particular the Hilbert norm is uniformly convex: for each $\varepsilon>0$ a single positive $\delta$ works for all such pairs. Of the $\ell^1$, Euclidean and $\ell^\infty$ norms on $\mathbb R^2$, only the Euclidean norm has this property.

Indeed, expanding $\langle x+y,x+y\rangle$ and $\langle x-y,x-y\rangle$ cancels the two mixed terms in their sum, giving

$$\left\|\frac{x+y}{2}\right\|^2+\frac{\|x-y\|^2}{4}=\frac{\|x\|^2+\|y\|^2}{2}\le1.$$

The assumed midpoint bound makes the first term at least $1-\varepsilon^2/4$. This gives the distance bound, including equality. For $\varepsilon>2$ no square root is needed: the distance between two points of the unit ball is at most two.

## Depends on

- [Hilbert space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/hilbert-space.md): the squared Hilbert norm is the inner product of a vector with itself.
- [Normed vector space](../../normed-spaces/normed-space.md): the closed unit ball consists of the vectors of norm at most one. In the plane the $\ell^1$ ball is the diamond $|s|+|t|\le1$, the Euclidean ball is the disk $s^2+t^2\le1$, and the $\ell^\infty$ ball is the square $\max(|s|,|t|)\le1$.

## Proof depends on

- [Two distinct $\ell^1$ unit vectors in $\mathbb{R}^2$ with a unit midpoint](../../sequence-spaces/geometry-of-finite-dimensional-p-spaces/not-strict-convex-pi-lp-two-one.md): in the diamond, $(1,0)$ and $(0,1)$ are at $\ell^1$ distance two. Their midpoint lies on the same boundary edge, so it has norm one. Taking $\varepsilon=1$ rules out every positive $\delta$.
- [Two distinct $\ell^\infty$ unit vectors in $\mathbb{R}^2$ with a unit midpoint](../../sequence-spaces/geometry-of-finite-dimensional-p-spaces/not-strict-convex-pi-lp-two-top.md): in the square, $(1,1)$ and $(1,-1)$ are at $\ell^\infty$ distance two but their midpoint $(1,0)$ still has norm one. The same choice of $\varepsilon$ rules out uniform convexity. The disk is covered by the Hilbert estimate.
- [Strict and uniform convexity agree in finite dimensions](strict-convex-space-iff-uniform-convex-s.md): a uniformly convex plane is strictly convex, so the two witnesses above, which show that the $\ell^1$ and $\ell^\infty$ planes are not strictly convex, also show that they are not uniformly convex.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=37), AMS Graduate Studies in Mathematics 157 (2014), §0.3. The midpoint estimate is posed as an exercise in Problem 0.21, printed p. 25, using the parallelogram identity (0.47) on p. 23. Problem 0.21 only asks which of the three plane norms is uniformly convex and prints no answer; the comparison rests on the results linked under Proof depends on.
