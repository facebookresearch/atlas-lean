# Multiplication by m has degree m squared

For a nonzero integer $m$, multiplication by $m$ on an elliptic curve is an isogeny of degree $m^2$. It is separable exactly when $m$ is not divisible by the characteristic.

Let $E$ be an elliptic curve over a field $k$ and $m$ a nonzero integer. Then the [isogeny](isogeny-of-elliptic-curves.md) $[m]\colon E\to E$, $P\mapsto mP$, is nonzero and

$$
\deg[m]=m^2 .
$$

It is separable if and only if $\operatorname{char}k$ does not divide $m$; in characteristic $0$ it is always separable. For $m=0$ the map $[0]$ is the zero isogeny, of degree $0=0^2$.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)

## Proof depends on

- [The kernel of a nonzero isogeny has order its separable degree](kernel-order-equals-separable-degree.md)
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md), its item 2 over $S=\operatorname{Spec}k$ with $g=1$
- [The principal polarization of an elliptic curve](../../principal-polarization-of-an-elliptic-curve.md), its item 1, for $E$ as an abelian variety of dimension $1$

## Expansion

- Prove that a nonzero isogeny whose $x$-coordinate map is $a(x)/b(x)$, with $a$ and $b$ coprime, has degree $\max\{\deg a,\deg b\}$ (Galbraith, 2012, Lemma 9.6.13).
- Prove that an isogeny $\alpha(x,y)=\bigl(u(x)/v(x),\ (s(x)/t(x))\,y\bigr)$ in standard form is separable exactly when the derivative of $u/v$ is nonzero (not covered in Sutherland, 2021, Lecture 5).
- Define the division polynomials of $E\colon y^2=x^3+Ax+B$ by $\psi_0=0$, $\psi_1=1$, $\psi_2=2y$, $\psi_3=3x^4+6Ax^2+12Bx-A^2$, $\psi_4=4y(x^6+5Ax^4+20Bx^3-5A^2x^2-4ABx-A^3-8B^2)$, $\psi_{2n+1}=\psi_{n+2}\psi_n^3-\psi_{n-1}\psi_{n+1}^3$, $\psi_{2n}=\psi_n(\psi_{n+2}\psi_{n-1}^2-\psi_{n-2}\psi_{n+1}^2)/(2y)$ and $\psi_{-n}=-\psi_n$, reduced modulo the curve equation, together with $\phi_n=x\psi_n^2-\psi_{n+1}\psi_{n-1}$ and $\omega_n=(\psi_{n+2}\psi_{n-1}^2-\psi_{n-2}\psi_{n+1}^2)/(4y)$ (Sutherland, 2021, Lecture 5, the definitions before Lemma 5.20).
- Prove that for $E\colon y^2=x^3+Ax+B$ and every nonzero integer $n$ the rational map $(x,y)\mapsto\bigl(\phi_n(x)/\psi_n^2(x),\ \omega_n(x,y)/\psi_n^3(x,y)\bigr)$ sends each $P\in E(\bar k)$ to $nP$ (stated without proof in Sutherland, 2021, Lecture 5, Theorem 5.21).
- Prove that for every positive integer $n$ the polynomial $\phi_n(x)$ has leading term $x^{n^2}$ (Sutherland, 2021, Lecture 5, Lemma 5.22).
- Prove that for every positive integer $n$ one has $\psi_n^2(x)=n^2x^{n^2-1}+\cdots$, with the omitted terms of degree less than $n^2-1$ (Sutherland, 2021, Lecture 5, Corollary 5.23).
- Prove that for $E\colon y^2=x^3+Ax+B$ the polynomials $\phi_n(x)$ and $\psi_n^2(x)$ are relatively prime (Sutherland, 2021, Lecture 5, Lemma 5.24).
- Prove that for a general Weierstrass model, with $\psi_2,\psi_3,\psi_4$ and the recurrence for $\omega_n$ modified and the recurrences for $\phi_n$ and $\psi_n$ unchanged, the division-polynomial formula for $[n]$ holds over fields of every characteristic, including $2$ and $3$ (stated without proof in Sutherland, 2021, Lecture 5, footnotes 1 and 5).

For a curve $y^2=x^3+Ax+B$ (characteristic not $2$ or $3$), Sutherland writes $[n]$ for $n>0$ in terms of the division polynomials as $(\phi_n/\psi_n^2,\ \omega_n/\psi_n^3)$ and shows that $\phi_n$ has degree $n^2$, that $\psi_n^2$ has smaller degree and that the two are coprime, so $\deg[n]=n^2$; $[-n]=[-1]\circ[n]$ has the same degree. The leading term $n^2x^{n^2-1}$ of $\phi_n'$ is nonzero exactly when the characteristic does not divide $n$, which gives separability; when it divides $n$, the kernel of $[n]$ has fewer than $n^2$ points, so $[n]$ is inseparable by the kernel count. For general Weierstrass models and every characteristic, this page uses the abelian-scheme route: $E$ is an abelian variety of dimension $g=1$ over $\operatorname{Spec}k$, and for $n=|m|>0$ the page on isogenies of abelian schemes makes $[n]$ finite, flat and surjective with kernel of rank $n^{2g}=n^2$, the degree being the rank of $[n]_*\mathcal{O}_E$, which for a finite flat morphism of integral curves is the degree of the function-field extension; it is étale exactly when the characteristic does not divide $n$, and a finite flat isogeny of curves is étale exactly when it is separable (a separable isogeny is unramified, Galbraith, Section 9.6, after Lemma 9.6.4). Negation is an isomorphism, so $\deg[m]=\deg[n]$, and $m=0$ is handled above. Galbraith instead gets the degree from the dual isogeny and separability from the invariant differential, $[m]^*\omega=m\,\omega$; the page on the dual isogeny uses the degree of $[m]$, so that route is not a dependency here. A good expansion adds pages for the comparison of the rank of $f_*\mathcal{O}$ with the function-field degree and of étaleness with separability for isogenies of elliptic curves.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 5: Isogeny kernels and division polynomials](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf), Theorem 5.25.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Corollary 9.6.28 and Corollary 9.7.3.
- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Section 2.2.
