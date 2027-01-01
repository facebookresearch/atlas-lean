# The two orders of the hyperbolic tangent factors

For $r>1$ put $t(x)=\tanh(rx)$, $s(x)=\operatorname{sech}(rx)$ and $W=(r+1)s^2$. On $H^1(\mathbb R;\mathbb C)$ set $Au=u'+tu$ and $Bu=-u'+tu$, with values in $L^2$. For $v,u\in H^1$, with inner product linear in the second slot,

$$
\begin{aligned}
\langle Av,u\rangle&=\langle v,Bu\rangle,\\
\langle Av,Au\rangle&=q_W(v,u)+\langle v,u\rangle,\\
\langle Bv,Bu\rangle&=\langle v',u'\rangle+\langle v,u\rangle
 +(r-1)\int_{\mathbb R}s^2\overline v u.
\end{aligned}
$$

These are form identities; they do not require that $Au$ or $Bu$ have an $L^2$ derivative. In particular $\|Bu\|_2^2\ge\|u\|_2^2$.

## Depends on

- [Weak eigenvectors and moments of negative eigenvalues on the line](weak-eigenvectors-and-spectral-moments-on-the-line.md)
- [Weak derivative](../../../function-spaces/sobolev-embedding-theorem/is-weak-deriv.md): take first derivatives of real and imaginary parts.
- [Sobolev space](../../../function-spaces/sobolev-embedding-theorem/mem-sobolev-wk.md): use order one and exponent two on the real line.

## Proof depends on

- [Integration by parts for two whole-line Sobolev functions](../../../distributions/distributional-derivatives/weak-differentiation-on-the-real-line/integration-by-parts-for-two-whole-line-sobolev-functions.md)
- [Derivative of the hyperbolic tangent](../../../special-functions/elementary-transcendental-functions/inverse-hyperbolic-functions/has-deriv-at-tanh.md)

## Expansion

Test the weak derivative of $u$ against $t$ times a test function to justify $(tu)'=t' u+tu'$ in $L^2$. Integrate the cross terms before substituting $t^2=1-s^2$.

## Sources

Derived here, with the [whole-line conventions](weak-eigenvectors-and-spectral-moments-on-the-line.md).
