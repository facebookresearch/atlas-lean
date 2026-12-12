# Weyl boundary-limit existence is independent of the left angle

Consider the real Sturm–Liouville expression $\tau f=r^{-1}(-(pf')'+qf)$ on $(a,b)$ with $p,r>0$ almost everywhere and $1/p,q,r$ locally integrable. Assume the left endpoint $a$ is finite and regular (all three coefficients are integrable up to $a$), and the right endpoint $b$ is limit point. For $\operatorname{Im}z>0$ take a nonzero solution $u_b$ of $\tau u=zu$ square integrable near $b$ with respect to $r\,dx$; it is unique up to scale. Put $h=u_b(z,a)$ and $d=(pu_b')(z,a)$, the value and quasi-derivative traces. For each left boundary angle $\alpha\in[0,\pi)$ write its Weyl coefficient as

$$m_\alpha(z)=\frac{\cos\alpha\,d+\sin\alpha\,h}{\cos\alpha\,h-\sin\alpha\,d}.$$

For a fixed real energy $E$, the vertical limit $\lim_{\varepsilon\downarrow0}m_\alpha(E+i\varepsilon)$ exists in $\mathbb C\cup\{\infty\}$ for one angle if and only if it exists there for every angle. Infinity is one point, so convergence to it means divergence in modulus. The values need not be equal; even whether the limit is finite can depend on the angle.

## Depends on

- [Absolutely continuous function on an interval](../../../../MeasureTheory/real-functions/absolutely-continuous-functions/absolute-continuity-on-an-interval/absolutely-continuous-on-interval.md): use the regular endpoint traces of the solution and its locally absolutely continuous quasi-derivative.
- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): square integrability at the limit-point end refers to the measure with density $r$.
- [The projective line is the one-point compactification](../../../../Geometry/affine-and-projective-geometry/projective-line/one-point-compactification/homeomorph-projectivization.md): the extended complex line has one point at infinity; a pole of a change of coordinates is not a failure of convergence in this space.

## Proof depends on

- [Homeomorph](../../../../Geometry/euclidean-geometry/inversion/inversion-in-spheres-and-moebius-transformations/homeomorph.md): changing the real left angle changes the quotient by a fractional-linear map of determinant one. It and its inverse are continuous on the sphere, including at poles, so each full boundary limit gives the other.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=256), AMS Graduate Studies in Mathematics 157 (2014), §9.5, last sentence of Remark 9.26, p. 244. The endpoint quotient is (9.52), p. 235; the angle-change identity (9.72) is posed in Problem 9.10, p. 238, and used in the proof of Lemma 9.24, p. 243. The pointwise independence statement itself is in the remark.
