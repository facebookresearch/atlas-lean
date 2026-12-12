# Cerreia-Vioglio et al. monotone Bernoullian Archimedean preferences

Every monotone, Bernoullian, Archimedean preference over acts carries a unique revealed set of priors: its unambiguous part is unanimity over that set, and each act is valued between its worst and best expected utility across the set.

**Setting.** Work in the Anscombe–Aumann setting with states $S$, algebra $\Sigma$, convex consequence set $X$ and simple acts $\mathcal{F}$. A preference $\succsim$ is MBA if it is a monotone, Archimedean-continuous, nondegenerate weak order satisfying independence on constant acts (Bernoullian). Let $\succsim^{*}$ be its unambiguous preference relation.

**Theorem (Cerreia-Vioglio, Ghirardato, Maccheroni, Marinacci and Siniscalchi 2011).** If $\succsim$ is MBA, there are a nonconstant affine $u:X\to\mathbb{R}$, a unique nonempty weak*-compact convex set $C$ of finitely additive priors, and a representation $V$ of $\succsim$ such that $f\succsim^{*}g$ iff $\int u(f)\,dp\ge\int u(g)\,dp$ for all $p\in C$, and for every act $f$ there is $\alpha(f)\in[0,1]$ with

$$
V(f)=\alpha(f)\min_{p\in C}\int u(f)\,dp+\bigl(1-\alpha(f)\bigr)\max_{p\in C}\int u(f)\,dp.
$$

**Conventions.** Maxmin, variational, smooth and Choquet preferences are MBA; $\alpha(f)$ is determined on acts that are not unanimously ranked against constants.

## Expansion

- Use the Bernoullian axiom to obtain $u$ and reduce $\succsim$ to a monotone normalized continuous functional $I$.
- Characterize the unambiguous relation through the Clarke differential of $I$, whose closed convex hull gives $C$, and prove unanimity via a Bewley-type separation.
- Show $I$ lies between the lower and upper envelopes over $C$, which yields $\alpha(f)$.

## Depends on

- [Unambiguous preference relation](unambiguous-preference-relation.md)

## Proof depends on

- [Bewley Knightian decision theory](bewley-knightian-decision-theory.md)

## Sources

- [Cerreia-Vioglio, Ghirardato, Maccheroni, Marinacci and Siniscalchi (2011), Rational preferences under ambiguity, Economic Theory 48](https://doi.org/10.1007/s00199-011-0643-5)
