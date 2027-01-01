# Green-row pairing for compact spectral data

**Lemma (Teschl, §9.3, proof of Lemma 9.15, (9.59), p. 236).** Let $A$ be the separated self-adjoint Sturm–Liouville realization on $L^2((a,b),r\,dx)$ with regular left endpoint $a$, positive weight $r$, boundary-normalized left solution $s$, and normalized right solution $u_b$. Let $U$ be the scalar unitary transform with real kernel $s(\lambda,x)$ and spectral measure $\mu$. Fix $z\in\rho(A)$, and write $G(z,x,y)=s(z,\min(x,y))u_b(z,\max(x,y))$. If $F\in L^1(\mathbb R,d\mu)\cap L^2(\mathbb R,d\mu)$ has compact support and $f=U^{-1}F$, then for every $x\in(a,b)$,

$$\int_a^b G(z,x,y)f(y)r(y)\,dy=\int_{\mathbb R}\frac{s(\lambda,x)}{\lambda-z}F(\lambda)\,d\mu(\lambda).$$

The reciprocal is taken as the essentially bounded resolvent multiplier, with its values on null sets immaterial.

**Proof.** Splitting the spatial integral at $x$ gives $u_b(z,x)$ times the integral of $s(z,y)f(y)r(y)$ from $a$ to $x$, plus $s(z,x)$ times the integral of $u_b(z,y)f(y)r(y)$ from $x$ to $b$. The two solution factors under the integrals are square integrable on their respective sides by Lemma 9.7. Thus Cauchy–Schwarz gives absolute convergence, and the split expression is continuous in $x$. On the spectral side, the normalized solution is continuous in $x$ and bounded on products of compact spectral and interior spatial intervals. Compact support and integrability of $F$ therefore give continuity there as well. The Green representation and the inverse transform applied to the resolvent multiplier identify the two sides in spatial $L^2$. Since $r>0$ almost everywhere, two continuous representatives that agree in this space agree at every interior point.

The pairing is bilinear, not sesquilinear. Because the kernel in (9.46) is real, $U$ commutes with complex conjugation, so unitarity transports the bilinear pairing with any spatial $L^2$ row to the bilinear pairing with its transform. Compact tests on sets of finite $\mu$-measure determine the spectral integrand almost everywhere: the measure in (9.46) is a rescaling of a finite spectral measure by a finite measurable weight. This identifies the integrand with the transformed row without assuming in advance that the integrand is globally square integrable.

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)

## Proof depends on

- [Arbitrary-Hilbert spectral resolution and measurable calculus](../../unbounded-self-adjoint-and-trace-class-operators.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=248), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, proof of Lemma 9.15, (9.57) and (9.59), p. 236, and (9.45)–(9.47), p. 234; §9.2, Lemma 9.7 and its proof, (9.27)–(9.28), pp. 224–225.
