# An entire solution pair for the free radial equation

Fix an integer $\ell \ge 0$. For
$w \ne 0$ write $D_w = w^{-1} \frac{d}{dw}$ and let

$$j_\ell(w) = (-w)^\ell D_w^\ell \frac{\sin w}{w}, \qquad
y_\ell(w) = -(-w)^\ell D_w^\ell \frac{\cos w}{w}$$

be the spherical Bessel and Neumann functions. For $r > 0$ and $k^2 = z \ne 0$ put

$$F_\ell(z, r) = k^{-\ell} r j_\ell(k r), \qquad G_\ell(z, r) = k^{\ell + 1} r y_\ell(k r).$$

For each fixed $r > 0$ these expressions are single-valued entire functions of $z$ after
extension at zero: there are functions $F_\ell(\cdot, r)$ and $G_\ell(\cdot, r)$, complex
differentiable on all of $\mathbb{C}$, that agree with the displayed expressions at every
$z \ne 0$ for every choice of $k$ with $k^2 = z$; by continuity their values at $z = 0$ are the
limits of these expressions. For every complex energy $z$, the solutions on $r > 0$ of

$$-u''(r) + \frac{\ell(\ell + 1)}{r^2} u(r) = z u(r),$$

that is, the functions $u$ twice differentiable at every $r > 0$ that satisfy the equation there,
are precisely the linear combinations of $F_\ell(z, \cdot)$ and $G_\ell(z, \cdot)$ on $r > 0$. No
boundary condition at infinity or square integrability is imposed.

## Sources

- [G. Teschl, *Mathematical Methods in Quantum Mechanics* (2nd ed., AMS Graduate Studies in Mathematics 157, 2014, §10.4, (10.54)–(10.56) and the note after (10.56), p. 267) (not read; unverified)](<https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf>) gives the solution pair and its entire dependence on $z$. Both arguments of the Wronskian include the factor $r$ from (10.55). For the Wronskian convention and initial-value uniqueness see (9.5)–(9.6) and Theorem 9.1, p. 218 (not read; unverified); for the powers at zero energy see the proof of Theorem 10.9, p. 266 (not read; unverified).
- Mathlib supplies the [complex cosine and sine series](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean#L70-L79) used in the proof, not the radial solution-pair theorem.
