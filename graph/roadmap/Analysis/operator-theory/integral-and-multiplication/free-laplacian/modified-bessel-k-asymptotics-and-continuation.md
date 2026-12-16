# Asymptotics and analytic continuation of the modified Bessel kernel

For $\nu \in \mathbb R$ and $w \in \mathbb C$ with $\operatorname{Re} w > 0$, define the modified Bessel function of the second kind by

$$K_\nu(w) = \int_0^\infty e^{-w \cosh s} \cosh(\nu s)\, ds.$$

Then:

1. $K_\nu$ is [holomorphic](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md) on $\{w \in \mathbb C : \operatorname{Re} w > 0\}$ and satisfies $K_\nu(w) = K_{-\nu}(w)$;
2. as $|w| \to 0$ with $\operatorname{Re} w > 0$, $K_\nu(w) = \frac{\Gamma(|\nu|)}{2}(w / 2)^{-|\nu|}(1 + o(1))$ for $\nu \ne 0$ and $K_0(w) = -\log(w / 2) + O(1)$;
3. as $|w| \to \infty$ with $\operatorname{Re} w > 0$, $K_\nu(w) = \sqrt{\pi / (2w)}\, e^{-w}(1 + O(|w|^{-1}))$;
4. for $\nu = \pm \tfrac{1}{2}$, $K_{\pm 1/2}(w) = \sqrt{\pi / (2w)}\, e^{-w}$.

## Depends on

- [Holomorphic function on an open subset of $\mathbb{C}$](../../../complex-analysis/cauchy-theory/cauchy-riemann-equations/holomorphic-function.md)

## Proof depends on

None.

## Expansion

- Prove that for every $\nu \in \mathbb R$ and [compact](../../../../Topology/compactness/compact-subsets/compact-subset.md) $C \subset \{w \in \mathbb C : \operatorname{Re} w > 0\}$, $\int_0^\infty |e^{-w \cosh s} \cosh(\nu s)|\, ds$ converges uniformly on $C$ (Teschl, 2014, Section 7.5, Equations (7.52)–(7.53), p. 202).
- Prove that $K_\nu(w)$ satisfies the modified Bessel differential equation $K_\nu''(w) + w^{-1} K_\nu'(w) - (1 + \nu^2 w^{-2}) K_\nu(w) = 0$ on $\operatorname{Re} w > 0$ (used without proof in Teschl, 2014, Section 7.5, Equation (7.54), p. 202, citing Olver, Lozier, Boisvert, and Clark, 2010, NIST Handbook of Mathematical Functions, Equation 10.25.1).
- Prove that $K_\nu(w)$ has the small-argument asymptotics of clause 2 as $|w| \to 0$ (used without proof in Teschl, 2014, Section 7.5, Equation (7.55), p. 202, citing Olver, Lozier, Boisvert, and Clark, 2010, NIST Handbook of Mathematical Functions, Equations 10.30.2 and 10.30.3).
- Prove that $K_\nu(w)$ has the large-argument asymptotics of clause 3 as $|w| \to \infty$ (used without proof in Teschl, 2014, Section 7.5, Equation (7.56), p. 202, citing Olver, Lozier, Boisvert, and Clark, 2010, NIST Handbook of Mathematical Functions, Equation 10.40.2).
- Prove that $K_{1/2}(w) = \sqrt{\pi / (2w)}\, e^{-w}$ for $\operatorname{Re} w > 0$ (Teschl, 2014, Section 7.5, Equations (7.58)–(7.59), p. 203).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf), 2nd ed., Graduate Studies in Mathematics 157, AMS, 2014, Section 7.5, Equations (7.52)–(7.56) and (7.58)–(7.59), pp. 202–203.
- F. W. J. Olver, D. W. Lozier, R. F. Boisvert, and C. W. Clark, *NIST Handbook of Mathematical Functions*, Cambridge University Press, 2010, <https://dlmf.nist.gov/>: Equations 10.30.2, 10.30.3, 10.32.9, and 10.40.2.
