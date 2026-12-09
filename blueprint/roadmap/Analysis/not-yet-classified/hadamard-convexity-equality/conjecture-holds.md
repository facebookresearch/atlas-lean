# Conjecture holds

The conjecture holds: some transcendental entire function attains two-sided zero slope.
The witness is `(1 - z) * exp (5 * z - z ^ 2 / 2)` at radius `2`. For radii `r > 1` its maximum
modulus has a closed form, obtained by optimizing the real part of the point on the circle
(`maximum_candidate`), so for `s > 0` the logarithmic maximum modulus `log M(e^s)` equals a smooth
function `L` of `s`. Hence `log M(e^s)` and its first derivative are differentiable on both sides
of `log 2`, direct differentiation gives `b(2) = 0`, and both one-sided limits of `b` at `2` are
`0` by continuity of the second derivative of `L`. The witness is transcendental by a degree
contradiction in a polynomial differential equation.

## Sources

- Hayman and Lingham, Research Problems in Function Theory, arXiv:1809.07200, Problem 2.18 and Update 2.18, https://arxiv.org/html/1809.07200; R. R. London, A note on Hadamard's three circles theorem, Bull. London Math. Soc. 9 (1977), no. 2, 182-185, https://doi.org/10.1112/blms/9.2.182.
