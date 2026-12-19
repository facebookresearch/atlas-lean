# The smooth output tail is controlled at another resolvent point

**Lemma (Teschl, proof of Lemma 12.7, §12.3, p. 289).** Let $H_0=-\Delta$ on complex $L^2(\mathbb R^n)$ with domain $H^2(\mathbb R^n)$, and let $R_0(w)=(H_0-wI)^{-1}$ for $w$ in its resolvent set, with $I$ the identity. Let $V$ be a real potential multiplier relatively bounded with respect to $H_0$ with bound less than one. Take a smooth $\phi:\mathbb R^n\to[0,1]$ that vanishes for $|x|\le1/2$ and equals one for $|x|\ge1$, and let $\phi_r$ be multiplication by $\phi(x/r)$ for $r>0$. For any two resolvent points $z_0,z$ and $r\ge1$, the operator norms on $L^2$ satisfy

$$
\|\phi_r V R_0(z)\|\le \bigl(1+|z-z_0|\,\|R_0(z)\|\bigr)\,\|\phi_r V R_0(z_0)\|.
$$

**Proof.** In the first resolvent identity (2.84), use the product order $R_0(z_0)R_0(z)$ to write

$$
R_0(z)=R_0(z_0)\bigl(I+(z-z_0)R_0(z)\bigr).
$$

Both resolvents map into $H^2(\mathbb R^n)$, so multiplication on the left by $\phi_r V$ is defined. Taking norms gives the bound. Its factor is independent of $r$, so integrability of the smooth output tail at $z_0$ implies integrability at every resolvent point $z$.

## Depends on

- [Smooth cutoffs bracket the exterior resolvent tails](smooth-cutoffs-bracket-the-exterior-resolvent-tails.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=301), 2nd ed., AMS Graduate Studies in Mathematics 157, §12.3, p. 289, the last estimate in the proof of Lemma 12.7; §2.4, p. 85, first resolvent identity (2.84).
