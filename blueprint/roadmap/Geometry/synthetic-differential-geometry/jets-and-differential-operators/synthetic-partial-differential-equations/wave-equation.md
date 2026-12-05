# The wave equation in dimensions 1, 2 and 3

Assume parameterwise scalar differential calculus, weak order-free entire
integration, and the period-normalized trigonometric data, including
$\sin\pi=0$ and the actual $2\pi$ period. Use the corresponding sphere and
ball quantities. For $\ddot Q=\Delta Q$:

- In dimension one, $S^t$ has initial state $(2\delta_0,0)$ and $B_t$ has
  initial state $(0,2\delta_0)$.
- In dimension three, $S^t+t^2\Delta B^t$ has state $(4\pi\delta_0,0)$ and
  $tS^t$ has state $(0,4\pi\delta_0)$.
- Push the two three-dimensional solutions forward to the first two
  coordinates for the dimension-two solutions, with the same states.

These are the source's fundamental solutions, not arbitrary-data uniqueness
or density kernels. The proof uses the sphere and ball derivative results,
quantity-calculus inheritance, cancellation, and projection/Laplacian compatibility.
Kock–Reyes §1 assumes $\cos\pi=-1$ and $\cos0=1$. The period-normalized data
also impose $\sin0=\sin\pi=0$ and $2\pi$-periodicity:
the boundary cancellations in §5 use these endpoint and period conditions.
No order or concrete smooth model is assumed.

## Depends on

- [Distributions as extensive quantities](distributions-synthetic.md)
- [Period-normalized trigonometric data](fundamental-wave-solutions/period-data.md)
- [Order-free entire integration](quantity-calculus/order-free-integration.md)
- [Period-normalized sphere quantities](fundamental-wave-solutions/sphere-quantity.md)
- [Ball quantities from spherical shells](fundamental-wave-solutions/ball-quantity.md)
- [Distributional derivatives in the extensive convention](quantity-calculus/quantity-derivative.md)

## Proof depends on

- [Extensive-quantity modules are Euclidean](quantity-calculus/euclidean-quantity-module.md)
- [Extensive quantities inherit entire integration](quantity-calculus/quantity-integration.md)
- [Time derivative of a diluted sphere quantity](fundamental-wave-solutions/sphere-time-derivative.md)
- [Time derivatives of scaled ball quantities](fundamental-wave-solutions/ball-time-derivative.md)
- [Orthogonal projection commutes with the quantity Laplacian](fundamental-wave-solutions/projection-laplacian.md)
- [Time differentiation commutes with linear transposition](quantity-calculus/transpose-time-differentiation.md)
- [Normalization of the collapsed sphere quantities](fundamental-wave-solutions/collapsed-sphere-normalization.md)

## Sources

- A. Kock and G. E. Reyes, “Some calculus with extensive quantities: wave equation”,
  *Theory and Applications of Categories* 11(14) (2003), 321–336, Theorems 7.1–7.3, §§5–6 proof ingredients; the period and polar endpoint data implicit in §5 are required explicitly.
  [Published article](https://users-math.au.dk/kock/korey7.pdf).
