# Asymptotics of the modified Bessel kernel

For $\nu \in \mathbb R$ and $w \in \mathbb C$ with $\operatorname{Re} w > 0$, define the modified Bessel function of the second kind by

$$K_\nu(w) = \int_0^\infty e^{-w \cosh s} \cosh(\nu s)\, ds.$$

Then:

1. $K_\nu(w) = K_{-\nu}(w)$;
2. as $|w| \to 0$ with $\operatorname{Re} w > 0$, $K_\nu(w) = \frac{\Gamma(|\nu|)}{2}(w / 2)^{-|\nu|}(1 + o(1))$ for $\nu \ne 0$ and $K_0(w) = -\log w\,(1 + o(1))$;
3. as $|w| \to \infty$ with $\operatorname{Re} w > 0$, $K_\nu(w) = \sqrt{\pi / (2w)}\, e^{-w}(1 + O(|w|^{-1}))$;
4. for $\nu = \pm \tfrac{1}{2}$, $K_{\pm 1/2}(w) = \sqrt{\pi / (2w)}\, e^{-w}$.

## Proof depends on

None.

## Expansion

- Prove that $K_\nu(w) = K_{-\nu}(w)$ for $\operatorname{Re} w > 0$ (stated without proof in Olver, Lozier, Boisvert and Clark, NIST Digital Library of Mathematical Functions, Release 1.2.8, 2026-09-15, Equations 10.27.3 and 10.32.9).
- Prove that $K_\nu(w) \sim \frac{1}{2}\Gamma(\nu)(w/2)^{-\nu}$ for $\nu > 0$ and $K_0(w) \sim -\log w$ as $w \to 0$ with $\operatorname{Re} w > 0$ (stated without proof in Olver, Lozier, Boisvert and Clark, NIST Digital Library of Mathematical Functions, Release 1.2.8, 2026-09-15, Equations 10.30.2, 10.30.3 and 10.32.9).
- Prove that $K_\nu(w) = \sqrt{\pi/(2w)}\, e^{-w}(1 + O(|w|^{-1}))$ as $|w| \to \infty$ with $\operatorname{Re} w > 0$ (stated without proof in Olver, Lozier, Boisvert and Clark, NIST Digital Library of Mathematical Functions, Release 1.2.8, 2026-09-15, Equations 10.40.2 and 10.32.9).
- Prove that $K_{1/2}(w) = K_{-1/2}(w) = \sqrt{\pi / (2w)}\, e^{-w}$ for $\operatorname{Re} w > 0$ (stated without proof in Olver, Lozier, Boisvert and Clark, NIST Digital Library of Mathematical Functions, Release 1.2.8, 2026-09-15, Equations 10.39.2 and 10.32.9).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 7.5, Equations (7.52)–(7.56) and (7.58)–(7.59), pp. 202–203.
- F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark, *NIST Digital Library of Mathematical Functions*, Release 1.2.8, 2026-09-15, <https://dlmf.nist.gov/>: Equations 10.27.3, 10.30.2, 10.30.3, 10.32.9, 10.39.2 and 10.40.2.
