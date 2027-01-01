# Weyl coefficients under a change of boundary angle

**Lemma (Teschl, Problem 9.10 and the proof of Lemma 9.24).** Let $\tau$ be a real Sturm–Liouville expression on $(a,b)$, with $a$ regular and $b$ limit point. For nonreal $z$, use the same nonzero solution $u_b$ of $\tau u_b=zu_b$ that is square integrable near $b$ in the Sturm–Liouville weight. For a real angle $\gamma$, let $m_\gamma(z)=N_\gamma/D_\gamma$ be its Weyl coefficient, where, writing $p$ for the leading coefficient,

$$D_\gamma=\cos\gamma\,u_b(a)-\sin\gamma\,(pu_b')(a),\qquad N_\gamma=\sin\gamma\,u_b(a)+\cos\gamma\,(pu_b')(a).$$

For real angles $\alpha$ and $\beta$, set $\delta=\alpha-\beta$. Then

$$m_\alpha(z)=F_\delta(m_\beta(z)),\qquad F_\delta(w)=\frac{\cos\delta\,w+\sin\delta}{\cos\delta-\sin\delta\,w}.$$

For every sequence $(z_n)$ in $\mathbb C\setminus\mathbb R$, the coefficients $m_\gamma(z_n)$ lie in the finite chart $\mathbb C\subset\mathbb{CP}^1=\mathbb C\cup\{\infty\}$. For every $w\in\mathbb{CP}^1$, one has $m_\beta(z_n)\to w$ if and only if $m_\alpha(z_n)\to F_\delta(w)$, with both limits taken in $\mathbb{CP}^1$. For finite $w$, a zero denominator gives $F_\delta(w)=\infty$. In particular, $|m_\beta(z_n)|\to\infty$ if and only if $m_\alpha(z_n)\to-\cot\delta$ when $\sin\delta\ne0$, or $m_\alpha(z_n)\to\infty$ when $\sin\delta=0$.

The endpoint quotient (9.52) is finite at nonreal $z$: a zero denominator would make $z$ an eigenvalue for the self-adjoint boundary condition at angle $\gamma$. The angle-change formula comes from rotating the ordered pair $(D_\beta,N_\beta)$ through $\delta$; the inverse rotates through $-\delta$. These rotations act continuously on $\mathbb{CP}^1$ and preserve $\mathbb{RP}^1=\mathbb R\cup\{\infty\}$ because their matrices are real. In this quotient convention $[0:1]$ is the sole point at infinity, and approaching it means the modulus of the quotient tends to infinity. The rotation sends $[0:1]$ to $[-\sin\delta:\cos\delta]$, giving the stated limit in each case.

## Depends on

- [Endpoint normalization of the Weyl solution](endpoint-normalization-of-the-weyl-solution.md)
- [The projective line is the one-point compactification](../../../../../Geometry/affine-and-projective-geometry/projective-line/one-point-compactification/homeomorph-projectivization.md): the real projective boundary has just one point at infinity.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=250), 2nd ed., AMS Graduate Studies in Mathematics 157, §9.3, endpoint quotient (9.52), p. 235, and Problem 9.10, angle change (9.72), p. 238; §9.5, use of (9.72) in the proof of Lemma 9.24, p. 243.
