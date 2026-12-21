# The logarithm of the modulus has no global harmonic conjugate

On $U=\mathbb C\setminus\{0\}$, the function $u(z)=\log|z|$ is harmonic. There is no harmonic function $v:U\to\mathbb R$ for which $u+iv$ is holomorphic on all of $U$.

## Depends on

- [Harmonic conjugate](harmonic-conjugate.md): the requested $v$ is one real-valued function on the entire punctured plane.
- [Modulus of a complex number](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/the-principal-logarithm-of-a-product/modulus-in-cartesian-coordinates.md): $|z|$ is positive on $U$.
- [Real logarithm](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-logarithm/log.md): the logarithm of that positive real number.

## Proof depends on

- [The logarithm of the norm is harmonic on the punctured plane](../fundamental-solutions-of-the-laplacian/harmonic-on-nhd-log-norm-euclidean-space.md): under $\mathbb C=\mathbb R^2$, this gives harmonicity away from the origin.
- [The principal logarithm is holomorphic on the slit plane with derivative 1/z](../../special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/principal-logarithm-holomorphic.md): near each nonzero $z$, rotate the slit away from $z$. For a suitable $|\lambda|=1$, the map $L(w)=\operatorname{Log}(\lambda w)$ then has real part $u(w)$ and derivative $1/w$ there.
- [A holomorphic function with holomorphic conjugate is constant](../../complex-analysis/cauchy-theory/cauchy-riemann-equations/exists-eq-on-const-of-differentiable-on.md): if $F=u+iv$ were holomorphic, $F-L$ would be purely imaginary on each such small disc. Its conjugate is its negative, hence holomorphic, so $F-L$ is constant on the disc.
- [The reciprocal function has no antiderivative on an annulus](../../complex-analysis/cauchy-theory/contour-integrals-and-antiderivatives/not-exists-has-deriv-at-inv-on-annulus.md): then $F'(w)=1/w$ on $U$, giving the impossible primitive even on $1<|w|<2$.

## Related topics

- [Harmonic functions on simply connected domains are real parts](../exists-differentiable-on-re-eq-of-harmon.md): simple connectivity suffices for existence; the punctured plane is not simply connected.

## Sources

- Jiří Lebl, [*Guide to Cultivating Complex Analysis*](https://www.jirka.org/ca/ca.pdf#page=167), v1.10 (November 5, 2026), §7.1, paragraph following Definition 7.1.5 and Proposition 7.1.6, printed p. 167. The paragraph gives the punctured-plane example and refers to the uniqueness proposition for its explanation.
