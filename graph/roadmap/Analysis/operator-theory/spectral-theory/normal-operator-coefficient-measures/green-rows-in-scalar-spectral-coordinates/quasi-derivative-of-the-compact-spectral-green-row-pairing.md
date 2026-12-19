# Quasi-derivative of the compact spectral Green-row pairing

**Lemma (Teschl, §9.3, proof of Lemma 9.15, differentiation of (9.59), p. 236).** Let $A$ be the separated self-adjoint Sturm–Liouville realization on $L^2((a,b),r\,dx)$ with regular left endpoint $a$. Write $p$ for the leading coefficient and $v^{[1]}$ for the locally absolutely continuous representative of $pv'$. Let $s$ and $u_b$ be the normalized left and right solutions, and let $U$ be the scalar unitary transform with kernel $s(\lambda,x)$ and measure $\mu$. Fix $z\in\rho(A)$. For each $x\in(a,b)$ define $H_x(y)=u_b^{[1]}(z,x)s(z,y)$ for $y<x$ and $H_x(y)=s^{[1]}(z,x)u_b(z,y)$ for $y>x$, with any value at $y=x$. If $F\in L^1(\mathbb R,d\mu)\cap L^2(\mathbb R,d\mu)$ has compact support and $f=U^{-1}F$, then for every $x\in(a,b)$,

$$\int_a^b H_x(y)f(y)r(y)\,dy=\int_{\mathbb R}\frac{s^{[1]}(\lambda,x)}{\lambda-z}F(\lambda)\,d\mu(\lambda).$$

The reciprocal is taken as the essentially bounded resolvent multiplier, with its values on null sets immaterial.

**Proof.** In (9.59), split the spatial integral at $x$ and differentiate the two products almost everywhere. The integrals with moving limits are locally absolutely continuous. The terms from those limits are opposite multiples of $u_b(z,x)s(z,x)f(x)r(x)$, so they cancel. Multiplication by $p(x)$ leaves exactly the pairing with $H_x$. The left and right solutions are square integrable on their respective sides, so $H_x$ is a spatial $L^2$ row at each $x$. Its pairing is continuous in $x$ by the split formula and continuity of the quasi-derivatives.

On the spectral side, the normalized solutions and their quasi-derivatives are bounded on products of compact spectral and interior spatial intervals. To take the quasi-derivative under the integral, write the increment of $s(\lambda,\cdot)$ as the integral of $s^{[1]}(\lambda,\cdot)/p$. Local integrability of $1/p$, the bounded resolvent multiplier, and compactly supported integrable $F$ allow the two integrals to be interchanged. The resulting quasi-derivative is the displayed spectral integral, which is continuous in $x$. The two quasi-derivatives agree almost everywhere by (9.59), hence their continuous representatives agree at every interior point. For each fixed $x$, the bilinear compact-test argument for the undifferentiated pairing applies to $H_x$ as well.

## Depends on

- [Regular left basis and normalized right solution](regular-left-basis-and-normalized-right-solution.md)

## Proof depends on

- [Green-row pairing for compact spectral data](green-row-pairing-for-compact-spectral-data.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=248), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, proof of Lemma 9.15, (9.57)–(9.59), p. 236, and (9.45)–(9.47), p. 234; §9.2, Lemma 9.7 and its proof, (9.27)–(9.28), pp. 224–225.
