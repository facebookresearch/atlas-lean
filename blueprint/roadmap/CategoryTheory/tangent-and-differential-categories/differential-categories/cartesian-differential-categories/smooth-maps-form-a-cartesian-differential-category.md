# Smooth maps between Euclidean spaces form a cartesian differential category

Let $\mathcal S$ be the category whose objects are the finite-dimensional real vector spaces, or
equivalently the spaces $\mathbb R^n$, $n\in\mathbb N$, and whose morphisms are the smooth
($C^\infty$) maps. With the cartesian products of vector spaces and the pointwise sum of maps,
$(f+g)(x)=f(x)+g(x)$, it is a cartesian left additive category, and

$$
D[f]\,(v,x)=f'(x)(v),
$$

the derivative of $f$ at the point $x$ applied to the direction $v$, is a cartesian differential
operator on it. For $f=(f_1,\ldots,f_m):\mathbb R^n\to\mathbb R^m$ this is the Jacobian matrix of
$f$ at $x$ applied to $v$:

$$
D[f]\,(v,x)=\Bigl(\sum_{i=1}^n\frac{\partial f_j}{\partial x_i}(x)\,v_i\Bigr)_{j=1}^m .
$$

So $\mathcal S$ is a [cartesian differential category](cartesian-differential-category.md), in
which axiom 7 expresses the symmetry of second partial derivatives.

## Depends on

- [Cartesian differential categories](cartesian-differential-category.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Derivative at a point](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)

## Proof depends on

## Sources

- R. F. Blute, J. R. B. Cockett and R. A. G. Seely, *Cartesian differential categories*, Theory and
  Applications of Categories 22 (2009), no. 23, 622–672: the opening of §1 (pointwise sums of
  smooth maps), the example following Definition 2.1.4, with the differential operator given by
  the Jacobian matrix, and Remark 2.1.3.
  [TAC](http://www.tac.mta.ca/tac/volumes/22/23/22-23abs.html).
- J. R. B. Cockett and G. S. H. Cruttwell, *Differential structure, tangent structure, and SDG*,
  Applied Categorical Structures 22 (2014), no. 2, 331–417, doi:10.1007/s10485-013-9312-0,
  Example 4.3.
  [Authors' copy](https://www.reluctantm.com/gcruttw/publications/sman3.pdf).
