# Boundary-value limit of the radial free Green kernel

Let $n \ge 1$, $\nu = n/2 - 1$, and let $G_n(z, r)$ be the [radial Green kernel of the free resolvent](radial-green-kernel-of-the-free-resolvent.md) for $z \in \mathbb C \setminus [0, \infty)$ and $r > 0$. For every $\lambda > 0$ and $r > 0$, in terms of the [Bessel function of the first kind](../../../special-functions/bessel-functions/bessel-j.md) $J_\nu$,

$$\lim_{\varepsilon \downarrow 0} \frac{1}{\pi} \operatorname{Im} G_n(\lambda + i\varepsilon, r) = \frac{1}{4\pi} \left(\frac{\sqrt{\lambda}}{2\pi r}\right)^\nu J_\nu(r\sqrt{\lambda}).$$

## Depends on

- [Radial Green kernel of the free resolvent](radial-green-kernel-of-the-free-resolvent.md)
- [Bessel function of the first kind](../../../special-functions/bessel-functions/bessel-j.md)

## Proof depends on

- [Radial Green kernel of the free resolvent](radial-green-kernel-of-the-free-resolvent.md)

## Expansion

- Prove that as $\varepsilon \downarrow 0$ for $\lambda > 0$, the principal square root $a_\varepsilon = \sqrt{-(\lambda + i\varepsilon)}$ with $\operatorname{Re} a_\varepsilon > 0$ converges to $-i\sqrt{\lambda}$ (used without proof in Teschl, 2014, Section 7.5, proof of Theorem 7.22, p. 204).
- Prove that for every $x > 0$ and $\nu \in \mathbb R$, $K_\nu(-ix) = \frac{\pi i}{2} e^{i\pi\nu / 2} H_\nu^{(1)}(x)$ (used without proof in Teschl, 2014, Section 7.5, proof of Theorem 7.22, p. 204, citing Olver, Lozier, Boisvert, and Clark, 2010, NIST Handbook of Mathematical Functions, Equation 10.27.8).
- Prove that for every $x > 0$ and $\nu \in \mathbb R$, $\operatorname{Re} H_\nu^{(1)}(x) = J_\nu(x)$ (used without proof in Teschl, 2014, Section 7.5, proof of Theorem 7.22, p. 204, citing Olver, Lozier, Boisvert, and Clark, 2010, NIST Handbook of Mathematical Functions, Equation 10.4.3).

## Sources

- Gerald Teschl, *Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*, 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, author's online edition <https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf> (PDF of 13 March 2018, SHA-256 ee2cfd1c9fdc41ef5a585ef8e9657dc632f92b557aeb9c052afe5164a02a2917): §7.5, proof of Theorem 7.22, p. 204.
- F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark, *NIST Handbook of Mathematical Functions*, Cambridge University Press, 2010, <https://dlmf.nist.gov/>: Equations 10.4.3 and 10.27.8.
