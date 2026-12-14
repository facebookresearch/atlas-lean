# Explicit structure of $\overline{\mathcal{M}}_{0,3}$, $\overline{\mathcal{M}}_{0,4}$, and $\overline{\mathcal{M}}_{0,5}$

In genus $0$ with $n \ge 3$, every stable curve has trivial automorphism group, so $\overline{\mathcal{M}}_{0,n}$ is a smooth projective fine moduli scheme over $\mathbb{Z}$; in particular, $\overline{\mathcal{M}}_{0,3} \cong \operatorname{Spec} \mathbb{Z}$, $\overline{\mathcal{M}}_{0,4} \cong \mathbb{P}^1$, and $\overline{\mathcal{M}}_{0,5} \cong \operatorname{Bl}_{4} \mathbb{P}^2$.

Specifically:

1. **$(g, n) = (0, 3)$**: $\operatorname{PGL}_2$ acts simply transitively on ordered triples of distinct points of $\mathbb{P}^1$, so $(\mathbb{P}^1; 0, 1, \infty)$ is the unique stable $3$-pointed genus-$0$ curve up to unique isomorphism, giving $\overline{\mathcal{M}}_{0,3} = \mathcal{M}_{0,3} \cong \operatorname{Spec} \mathbb{Z}$ (dimension $0$, empty boundary);
2. **$(g, n) = (0, 4)$**: the universal curve $\pi_4 \colon \overline{\mathcal{M}}_{0,4} \to \overline{\mathcal{M}}_{0,3}$ is isomorphic to $\mathbb{P}^1_{\mathbb{Z}}$ via the cross-ratio $\lambda = \frac{(p_4 - p_1)(p_2 - p_3)}{(p_4 - p_3)(p_2 - p_1)}$ placing $(p_1, p_2, p_3, p_4)$ at $(0, 1, \infty, \lambda)$. The open locus is $\mathcal{M}_{0,4} \cong \mathbb{P}^1 \setminus \{0, 1, \infty\}$, and the three boundary points at $\lambda = 0, 1, \infty$ are the reducible curves $D(14|23), D(24|13), D(34|12)$, each consisting of two $\mathbb{P}^1$'s meeting at a node;
3. **$(g, n) = (0, 5)$**: $\overline{\mathcal{M}}_{0,5}$ is a smooth projective surface isomorphic to the blowup of $\mathbb{P}^2_{\mathbb{Z}}$ at $4$ points in general position (equivalently, the blowup of $\mathbb{P}^1 \times \mathbb{P}^1$ at the $3$ diagonal points $(0,0), (1,1), (\infty,\infty)$), carrying $\binom{5}{2} = 10$ boundary $(-1)$-curves $D(ij|klm)$ whose intersection graph is the Petersen graph.

## Depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Normal-crossings boundary divisor and dual-graph stratification](normal-crossings-boundary-stratification.md)

## Proof depends on

- [Deligne–Mumford–Knudsen compactification $\overline{\mathcal{M}}_{g,n}$](deligne-mumford-stack-of-stable-curves.md)
- [Universal curve isomorphism and forgetful morphism $\pi \colon \overline{\mathcal{M}}_{g,n+1} \to \overline{\mathcal{M}}_{g,n}$](universal-curve-and-forgetful-morphism.md)
- [Normal-crossings boundary divisor and dual-graph stratification](normal-crossings-boundary-stratification.md)

## Sources

- F. F. Knudsen, *The projectivity of the moduli space of stable curves, II: The stacks $M_{g,n}$*, Math. Scand. 52 (1983), §2, Corollary 2.6, pp. 186–187, [https://doi.org/10.7146/math.scand.a-12001](https://doi.org/10.7146/math.scand.a-12001).
- S. Keel, *Intersection theory of moduli space of stable $N$-pointed curves of genus zero*, Trans. Amer. Math. Soc. 330 (1992), §1, pp. 545–550, [https://doi.org/10.2307/2153922](https://doi.org/10.2307/2153922).
- J. Kock and I. Vainsencher, *An Invitation to Quantum Cohomology: Kontsevich's Formula for Rational Plane Curves*, Progress in Mathematics 249, Birkhäuser, 2007, Chapter 1, §1.3, pp. 15–28, [https://doi.org/10.1007/978-0-8176-4495-6](https://doi.org/10.1007/978-0-8176-4495-6).
