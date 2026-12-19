# The Witten–Kontsevich theorem

Witten's conjecture, proved by Kontsevich (1992), states that the generating function $Z_{\mathrm{WK}} = \exp(F)$ of $\psi$-class intersection numbers on $\overline{\mathcal{M}}_{g,n}$ is the unique formal $\tau$-function of the KdV hierarchy satisfying the string equation, equivalently satisfying all Virasoro constraints $L_m Z_{\mathrm{WK}} = 0$ ($m \ge -1$).

**Theorem (Witten 1991, Kontsevich 1992).** Let $F(\mathbf{t}; \hbar) = \sum_{g \ge 0} \hbar^{2g-2} F_g(\mathbf{t})$ be Witten's generating series of $\psi$-class intersection numbers on $\overline{\mathcal{M}}_{g,n}$, $Z_{\mathrm{WK}} = \exp(F)$, and $u = \hbar^2 \partial_{t_0}^2 F$. Then:

1. $u(\mathbf{t}; \hbar)$ satisfies the KdV hierarchy $\partial_{t_k} u = \partial_{t_0} R_{k+1}[u]$ for every integer $k \ge 0$;
2. $Z_{\mathrm{WK}}$ satisfies the string equation $L_{-1} Z_{\mathrm{WK}} = 0$ and the complete Virasoro constraints $L_m Z_{\mathrm{WK}} = 0$ for every integer $m \ge -1$;
3. all intersection numbers $\langle \tau_{d_1} \cdots \tau_{d_n} \rangle_g$ are uniquely determined by the DVV recursion from $\langle \tau_0^3 \rangle_0 = 1$.

Independent refereed proofs were subsequently given by Okounkov–Pandharipande (via Hurwitz numbers and the ELSV formula), Mirzakhani (via Weil–Petersson volumes of hyperbolic bordered surfaces), and Kazarian–Lando (via ELSV and KP).

## Depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)
- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series](virasoro-operators-for-witten-kontsevich.md)
- [Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions](dvv-recursion-from-virasoro-constraints.md)

## Proof depends on

- [Witten's free energy $F(t_0, t_1, \dots)$ and partition function $Z_{\mathrm{WK}}$](witten-free-energy-and-tau-function.md)
- [Gel'fand–Dikii polynomials and the formal KdV hierarchy](gelfand-dikii-polynomials-and-kdv-hierarchy.md)
- [Virasoro differential operators $L_m$ ($m \ge -1$) for the Witten–Kontsevich series](virasoro-operators-for-witten-kontsevich.md)
- [Dijkgraaf–Verlinde–Verlinde recursion and uniqueness of Virasoro solutions](dvv-recursion-from-virasoro-constraints.md)
- [Kontsevich's matrix Airy identity and identification with Witten's free energy](matrix-airy-identity-and-kontsevich-expansion.md)
- [Equivalence of the KdV hierarchy plus string equation with Virasoro constraints](kdv-and-string-equivalence-with-virasoro.md)
- [The descendant free energy as the stable Hurwitz constant term](descendant-free-energy-as-stable-hurwitz-constant-term.md)
- [The first Hurwitz KP equation in stable descendant coordinates](first-hurwitz-kp-equation-in-stable-descendant-coordinates.md)

## Expansion


This landmark umbrella theorem is still to be expanded through its complete proof chains:

- Kontsevich's ribbon-graph and matrix-Airy proof: verifying that $Z_K(\Lambda)$ matches $Z_{\mathrm{WK}}$ in Miwa variables and lies at the Kac–Schwarz Airy point of the Sato Grassmannian (Kontsevich 1992, Main Theorem);
- Kazarian–Lando (2007) and Okounkov–Pandharipande (2009) proofs from the ELSV formula: applying the Lambert Laplace transform to Hurwitz numbers and extracting the leading homogeneous $\psi$-class asymptotics as $\mu_i \to \infty$ to perform a $2$-reduction from KP to KdV (or directly recovering Kontsevich's ribbon-graph formula);
- independent proof via Mirzakhani's Weil–Petersson volume recursion and leading-degree asymptotics of $V_{g,n}(L_1, \dots, L_n)$ (Mirzakhani 2007, Theorem 1.2).

Kazarian–Lando distinguish their approach from the large-profile asymptotics of Okounkov–Pandharipande: they use [finite ELSV inversion](finite-elsv-inversion-for-descendant-intersections.md) to isolate pure $\psi$ intersections (Kazarian–Lando, arXiv:math/0601760v1, §§2.1–2.2, Eq. (6) and Theorem 2.1). The same cancellation identifies the [stable Hurwitz constant term](descendant-free-energy-as-stable-hurwitz-constant-term.md) with the descendant free energy. Taking the constant term of the [transformed first KP equation](first-hurwitz-kp-equation-in-stable-descendant-coordinates.md) and differentiating in $t_0$ gives the first KdV flow (ibid., §1, Eq. (2), and §§2.2–2.3, Eqs. (6)–(9)). The remaining steps in this chain are the cut-and-join and Grassmannian derivation of the Hurwitz KP input and the passage from the first KdV flow to the full hierarchy using the string and dilaton equations (ibid., §1 and §§3.2–3.3). The complete Kontsevich matrix-Airy, Okounkov–Pandharipande Hurwitz-asymptotic, and Mirzakhani Weil–Petersson proof chains are separate expansions.

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), Conjecture, pp. 243–310, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- M. Kontsevich, *Intersection theory on the moduli space of curves and the matrix Airy function*, Comm. Math. Phys. 147 (1992), Main Theorem, pp. 1–23, [https://doi.org/10.1007/BF02099526](https://doi.org/10.1007/BF02099526).
- M. Mirzakhani, *Weil–Petersson volumes and intersection theory on the moduli space of curves*, J. Amer. Math. Soc. 20 (2007), Theorem 1.2, pp. 1–23, [https://doi.org/10.1090/S0894-0347-06-00526-1](https://doi.org/10.1090/S0894-0347-06-00526-1).
- M. E. Kazarian and S. K. Lando, *An algebro-geometric proof of Witten's conjecture*, J. Amer. Math. Soc. 20 (2007), Theorem 1.2, pp. 1079–1089, [https://doi.org/10.1090/S0894-0347-07-00566-8](https://doi.org/10.1090/S0894-0347-07-00566-8).
- A. Okounkov and R. Pandharipande, *Gromov–Witten theory, Hurwitz numbers, and matrix models*, Proc. Sympos. Pure Math. 80.1, AMS, 2009, Theorem 1, pp. 325–414, [https://doi.org/10.1090/pspum/080.1/2483941](https://doi.org/10.1090/pspum/080.1/2483941).
