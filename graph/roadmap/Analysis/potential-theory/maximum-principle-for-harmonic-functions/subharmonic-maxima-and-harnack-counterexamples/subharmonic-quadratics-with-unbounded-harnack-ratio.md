# Positive subharmonic quadratics with unbounded Harnack ratio

For $M>0$, let $u_M(x)=1+Mx^2$ on $\mathbb R$. This is positive and subharmonic (in one dimension its second derivative is nonnegative). On the fixed open interval $I=(-1,1)$,

$$
 \inf_{x\in I}u_M(x)=1,\qquad \sup_{x\in I}u_M(x)=1+M.
$$

Thus no finite constant $C$ independent of $M$ can give $\sup_I u_M\le C\inf_I u_M$ even for this family.

## Depends on

- [Fréchet derivative at a point](../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Least upper bound of a subset](../../../../Order/ordered-sets/supremum.md): the infimum is the greatest lower bound; the supremum need not be attained.
- [Laplace–Beltrami operator](../../../../Geometry/differential-geometry/differentiable-manifolds/riemannian-geometry/spectral-geometry/laplace-beltrami-operator/laplacian.md): for a twice differentiable function on the Euclidean line, the Laplacian is the second derivative.

## Proof depends on

- [Laplacian of the squared norm](../laplacian-norm-sq.md): in dimension one the second derivative of $x^2$ is $2$, so $u_M$ has second derivative $2M$.
- [Least upper bound of a subset](../../../../Order/ordered-sets/supremum.md): the value at zero is the minimum, and $1+Mx^2$ tends to $1+M$ as $x$ tends to $1$ from below.

## Sources

- Bruce K. Driver, [*Analysis Tools with Applications*, Part II](https://mathweb.ucsd.edu/~bdriver/231-02-03/Lecture_Notes/PDE-Anal-Book/analpde2.pdf#page=134), UC San Diego lecture notes, June 9, 2003, §43.1, Remark 43.22, first example, p. 912; see Definition 43.10, p. 904, and the comparison (43.27) in Theorem 43.21, p. 911.

## Related topics

- [Harnack's inequality for harmonic functions](../harnack-inequality.md): this comparison requires harmonicity rather than subharmonicity.
