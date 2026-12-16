# Sign-variation bound for Laplace transforms

Let $f : \mathbb{R}_{\ge 0} \to \mathbb{R}$ be piecewise continuous (continuous except at finitely many points of each bounded interval) and right-continuous, $f(t) = \lim_{u \downarrow t} f(u)$ for every $t \ge 0$, and not identically zero. Right-continuity excludes isolated point values, which the Laplace transform ignores: two right-continuous functions that agree almost everywhere agree everywhere, so the sign count below is determined by $f$ up to null sets, and a right-continuous $f$ that is not identically zero is nonzero on a set of positive measure. Let $\sigma(f)$ be the number of sign changes of $f$, counted by alternations of nonzero signs at increasing sample points with intervening zeros ignored: the supremum of the $k \ge 0$ for which there are $0 \le t_0 < t_1 < \dots < t_k$ with $f(t_{i-1}) f(t_i) < 0$ for $1 \le i \le k$. Assume that $\sigma(f)$ is finite and that $f$ is of exponential order: $|f(t)| \le Me^{ct}$ for some constants $M$, $c$ and all $t \ge 0$. Then the Laplace transform $G(x) = \int_0^\infty f(t)e^{-tx}\,dt$, whose integral [converges absolutely](laplace-convergent-of-norm-le-exp.md) for every $x > c$, has at most $\sigma(f)$ zeros in $(c, \infty)$, counted with multiplicity.

This is a variant of the generalized Descartes rule of signs of Bhaskar and Song (2014, Theorem 4), and is not attributed to them. Their theorem is stated differently: they take a piecewise-continuous function that is not identically zero, without requiring right-continuity or exponential order, count its sign changes by their Definition 3 (a sign change point $t$ has $f = 0$ on some $(t, t')$, $t' \ge t$, and opposite strict signs on $(t - \varepsilon, t)$ and $(t', t' + \varepsilon)$, so intervals on which $f$ vanishes are skipped), and bound the number of roots of $G$ in $\mathbb{R}$, counted with multiplicity. The two counts disagree on functions whose zeros accumulate at the end of a gap of zeros (Expansion item 2), and agree when the zero set of $f$ in each bounded interval is a finite union of points and intervals, for example when $f$ is piecewise analytic with pieces that extend analytically across their finite endpoints; analyticity on the open pieces alone does not suffice, since zeros may accumulate at an endpoint, as in Expansion item 2.

## Depends on

- [The one-sided Laplace transform](laplace.md)
- [Convergence of the Laplace transform under an exponential bound](laplace-convergent-of-norm-le-exp.md)
- [Sign change points and their count](bhaskar-song-sign-change-points-and-count.md)

## Proof depends on

- [Strict positivity of a Laplace transform](strict-positivity-of-a-laplace-transform.md)
- [Holomorphy of the Laplace transform under an exponential bound](differentiable-on-laplace-of-norm-le-exp.md)
- [Rolle's theorem](../../../real-functions/differential-calculus/rolle-theorem.md)

## Expansion

- Prove that for every real $t_0$ and every $x > c$, $\frac{d}{dx}\bigl(e^{t_0 x} G(x)\bigr) = \int_0^\infty (t_0 - t) f(t) e^{-(t - t_0) x}\,dt$ (used without proof in Bhaskar and Song, 2014, Section 3, proof of Theorem 4).
- Prove that for $f = 1$ on $[0, 1)$, $f(t) = -A(t - 3)\sin^2(\pi/(t - 3))$ on $(3, 4)$ and $f = 0$ elsewhere, with $A > 0$ chosen so that $G(1) = 0$, $f$ has no [sign change point](bhaskar-song-sign-change-points-and-count.md), so $\nu(f) = 0$, while $\sigma(f) = 1$ (not covered in Bhaskar and Song, 2014, Section 2, Definition 3).
- Prove that if $F$ is real analytic and not identically zero on an open interval $I$, then the number of zeros of $F$ in $I$, counted with multiplicity, is at most one more than the number of zeros of $F'$ in $I$, counted with multiplicity (used without proof in Bhaskar and Song, 2014, Section 3, proof of Theorem 4).
- Prove that $G$ is not identically zero on $(c,\infty)$ (used without proof in Bhaskar and Song, 2014, Section 3, proof of Theorem 4).
- Prove that if $1\le\sigma(f)=k<\infty$, then there are a sign $s\in\{1,-1\}$ and a point $a\ge0$ such that $sf\ge0$ on $[0,a)$, $sf(v)>0$ for some $v<a$, and $g(t)=(t-a)f(t)$ is right-continuous, piecewise continuous and not identically zero, satisfies $\sigma(g)\le k-1$, and for every $c'>c$ satisfies $|g(t)|\le M'e^{c't}$ for all $t\ge0$ and some $M'$ (not covered in Bhaskar and Song, 2014, Section 3, proof of Theorem 4).

## Sources

- A. Bhaskar and Y. S. Song, Descartes' rule of signs and the identifiability of population demographic models from genomic variation data, Ann. Statist. 42 (2014), 2469–2493. <https://arxiv.org/abs/1309.5056>
