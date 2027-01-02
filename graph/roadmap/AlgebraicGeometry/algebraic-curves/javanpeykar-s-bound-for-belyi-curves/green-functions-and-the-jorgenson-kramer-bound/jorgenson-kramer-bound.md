# Bound for the Arakelov form of a Belyi cover in the hyperbolic metric

This node is still to be broken down. Let $\pi \colon Y \to X(2)$ be a
[Belyi cover](../belyi-cover-of-x2.md) with $Y$ of positive genus $g$. The topological fundamental
group of $Y(2)$ is $\Gamma(2)/\{\pm 1\}$, so $\pi^{-1}(Y(2)) = \Gamma' \backslash \mathbb{H}$ for a
subgroup $\Gamma' \subset \Gamma(2)/\{\pm 1\}$ of finite index; let $\Gamma \subset \Gamma(2)$ be
its inverse image, a cofinite Fuchsian group without elliptic elements. Let $\mu_{\mathrm{hyp}} =
\frac{i}{2} \frac{1}{\Im(\tau)^2} \, d\tau \, d\overline{\tau}$ be the hyperbolic metric and $\mu$
the [Arakelov $(1,1)$-form](../../arakelov-invariants-of-curves/arakelov-green-function.md) of $Y$, and let $F_\Gamma \colon
Y \to [0, \infty)$ be the unique continuous function that is smooth away from the cusps, vanishes at
the cusps and satisfies $\mu = \frac{1}{g} F_\Gamma \, \mu_{\mathrm{hyp}}$ away from them. Then

$$\sup_{\tau \in Y} F_\Gamma \le 64 \max_{y \in Y} (e_y)^2 \le 64 (\deg \pi)^2,$$

where $e_y$ is the ramification index of $y$ over $X(2)$.

## Depends on


- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)
- [Arakelov $(1,1)$-form and Arakelov–Green function](../../arakelov-invariants-of-curves/arakelov-green-function.md)
- [Arakelov density relative to hyperbolic area](arakelov-hyperbolic-density.md)

## Proof depends on


Its proof uses the inputs listed under Expansion.
- [Hyperbolic lattice-point count](hyperbolic-lattice-point-count.md)
- [Hyperbolic displacement under a real Möbius transformation](hyperbolic-matrix-displacement.md)

## Expansion

Equation (7) determines $F_\Gamma$ uniquely off the cusps because the hyperbolic area form is positive there; prescribing zero at the cusps determines its remaining values. The density definition does not assert smoothness at the added points. In a normalized cusp coordinate $q$, the ratio of the forms has a factor $|q|^2(\log|q|)^2$ multiplying the smooth Arakelov coefficient. This gives continuous extension by zero, not smooth extension in general: where the Arakelov coefficient at a cusp is nonzero, the restriction to the real cusp axis is a positive smooth factor times $x^2\log^2|x|$, whose second derivative is unbounded.

Identify the published counterparts of preprint §8.2, Proposition 6.1, and Lemma 6.2 in Bruin’s Mathematika article. The matrix-displacement identity gives the test $u(z,\gamma z)\le U$ for enumerating the elements in the diagonal count; it does not give the numerical bound by itself. At $U=2a^2-1$ with $a=1.44$, verify the region on which the modular-group count is at most $58$, its transfer to $\Gamma$, and the separate estimate required in the cusp regions. The count cannot have this bound on the entire quotient: at $z=iy$, translation by an integer $n$ has $u(iy,iy+n)=1+n^2/(2y^2)$, so the number of qualifying translations grows without bound as $y\to\infty$. This also applies to a finite-index subgroup, using translations by multiples of a fixed positive integer. State the two published estimates with their hypotheses and check how they apply with $\epsilon=2\deg\pi$ to give $64\max_{y\in Y}e_y^2$. The final degree bound uses $e_y\le\deg\pi$.

## Sources


- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §3.3, eq. (7), Definition 3.3.1 and Theorem 3.3.2, p. 107.
- P. Bruin, *Explicit bounds on automorphic and canonical Green functions of Fuchsian groups*,
  Mathematika 60 (2014), 257–306, <https://doi.org/10.1112/S0025579314000060> (not read here).
  Javanpeykar cites it as a 2013 preprint, to appear in Mathematika, with the locators Section 8.2,
  Proposition 6.1 and Lemma 6.2 (p. 107); those locators are the preprint's, as cited by
  Javanpeykar, and have not been checked against the published numbering.
- J. Jorgenson and J. Kramer, *Bounding the sup-norm of automorphic forms*, Geom. Funct. Anal. 14
  (2004), 1267–1277, as cited by Javanpeykar, Remark 3.3.3, p. 107, for a stronger nonexplicit
  version (not read here).
- P. Bruin, "An approximate spectral representation and explicit bounds for Green functions of Fuchsian groups", arXiv:1205.6306v2 (19 July 2012), §2.1 (cusp coordinates), §2.4, equation (2.10) (lattice-point count), and §4.2, equation (4.3) (matrix displacement). These locators refer to the arXiv version, not to the Mathematika numbering.

