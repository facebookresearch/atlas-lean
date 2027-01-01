# Negative energies force the first-order equation

For $r>1$ put $t(x)=\tanh(rx)$, $s(x)=\operatorname{sech}(rx)$ and $W=(r+1)s^2$. On $H^1(\mathbb R;\mathbb C)$ set $Au=u'+tu$ and $Bu=-u'+tu$, with values in $L^2$. If $u$ is a weak eigenvector of $W$ at energy $-k^2$ with $k>0$, then $w=Au$ lies in $H^1$ and satisfies

$$
Bw=(1-k^2)u,\qquad \|w\|_2^2\le\|Bw\|_2^2=(1-k^2)\|w\|_2^2.
$$

Consequently $Au=0$ and $k=1$.

## Depends on

- [Weak eigenvectors and moments of negative eigenvalues on the line](weak-eigenvectors-and-spectral-moments-on-the-line.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): take first derivatives of real and imaginary parts.
- [Sobolev space](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order one and exponent two on the real line.

## Proof depends on

- [The two orders of the hyperbolic tangent factors](the-two-orders-of-the-tanh-factors.md)

## Expansion

Use compactly supported smooth tests in the weak eigenvector identity to recover $w'$ in $L^2$. Only then use $w$ in the reversed form estimate.

## Sources

Derived here, with the [whole-line conventions](weak-eigenvectors-and-spectral-moments-on-the-line.md).
