# Zero Dirichlet data in a half-space

Let $H=\{x\in\mathbb R^n:x_n>0\}$, where $n\ge1$. For every $a\in\mathbb R$, the function

$$
u_a(x)=a x_n,\qquad x\in\overline H,
$$

is harmonic in $H$, extends continuously to $\overline H$ and equals zero on the hyperplane $x_n=0$. Thus the Dirichlet problem on $H$ with zero boundary values and no condition at infinity has infinitely many distinct classical solutions.

## Depends on

- [Is Harmonic On](../../../../../potential-theory/uniqueness-and-growth-of-harmonic-functions/amr22-problem3027/is-harmonic-on.md)
- [Continuous map between topological spaces](../../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Second derivative along a line](../../../../../potential-theory/maximum-principle-for-harmonic-functions/iterated-fderiv-two-apply-eq-deriv-deriv.md): the displayed function is linear, hence smooth. Along a coordinate line its slope is either $0$ or $a$, so its second derivative is zero. Its boundary value is zero, and evaluation at the last unit vector distinguishes the different parameters.

## Sources

- Juha Kinnunen, *Partial Differential Equations*, Aalto University, 2025, [§4.10, Theorem 4.56 and Remark 4.57(2), p. 135](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=138) (the bounded uniqueness theorem and its half-space counterexample); [Definition 4.1, p. 97](https://math.aalto.fi/~jkkinnun/files/pde.pdf#page=100) (classical harmonicity).

## Related topics

- [Constant Dirichlet data on a bounded smooth set](constant-dirichlet-data-on-a-bounded-smooth-set.md)
