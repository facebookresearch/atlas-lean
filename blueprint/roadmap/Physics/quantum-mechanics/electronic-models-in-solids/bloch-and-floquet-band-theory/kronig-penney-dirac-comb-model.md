# Kronig–Penney Dirac-comb periodic potential model

The Kronig–Penney Dirac-comb model describes a one-dimensional particle of mass $m > 0$ moving in a periodic array of delta-function barriers of strength $\alpha \in \mathbb{R}$ spaced by $a > 0$, encoded by a slope-jump condition at each lattice site.

Let $\hbar > 0$, $m > 0$, lattice spacing $a > 0$, and delta-potential strength $\alpha \in \mathbb{R}$. Formally corresponding to the periodic Schrödinger operator with potential $V(x) = \alpha \sum_{n \in \mathbb{Z}} \delta(x - na)$, the **Kronig–Penney Dirac-comb eigenvalue problem** at energy $E \in \mathbb{R}$ seeks continuous functions $\psi \in C(\mathbb{R};\mathbb{C})$ that are $C^2$ on each open interval $(na, (n+1)a)$ ($n \in \mathbb{Z}$), have finite one-sided derivatives $\psi'(na^\pm)$ at every lattice point, and satisfy

$$
-\frac{\hbar^2}{2m}\psi''(x) = E\psi(x) \qquad \text{for } x \in \mathbb{R} \setminus a\mathbb{Z},
$$

together with the **point-interaction jump conditions** at every $n \in \mathbb{Z}$:

$$
\psi(na^+) = \psi(na^-), \qquad \psi'(na^+) - \psi'(na^-) = \frac{2m\alpha}{\hbar^2}\psi(na).
$$

The dimensionless barrier-strength parameter is

$$
P = \frac{m\alpha a}{\hbar^2} \in \mathbb{R},
$$

with $P > 0$ representing repulsive barriers, $P < 0$ attractive wells, and $P = 0$ the free particle.

## Context

Standard exactly solvable undergraduate-to-graduate continuum model of electronic band formation, obtained as the zero-width constant-area limit of the original rectangular-barrier potential of Kronig and Penney (1931).

## Depends on

- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](periodic-schrodinger-floquet-monodromy.md)

## Proof depends on

None.

## Expansion

The jump condition at $x = na$ comes from integrating the formal delta-potential Schrödinger equation over $[na-\varepsilon, na+\varepsilon]$ and letting $\varepsilon \to 0^+$. Equivalently, the one-period transfer matrix across $(0^-, a^-)$ is the product of the free-propagation matrix across $(0, a)$ and the delta-kick matrix with lower-left entry $2P/a$.

## Sources

- R. de L. Kronig and W. G. Penney, "Quantum mechanics of electrons in crystal lattices", *Proceedings of the Royal Society of London A* 130, 499–513 (1931), [doi.org](https://doi.org/10.1098/rspa.1931.0019).
- C. Kittel, *Introduction to Solid State Physics*, 8th ed. (Wiley, 2005), Chapter 7, pp. 166–168.
- S. Albeverio, F. Gesztesy, R. Høegh-Krohn and H. Holden, *Solvable Models in Quantum Mechanics*, 2nd ed. (AMS Chelsea, 2005), Section III.2.3, [AMS page](https://bookstore.ams.org/chel-350).
