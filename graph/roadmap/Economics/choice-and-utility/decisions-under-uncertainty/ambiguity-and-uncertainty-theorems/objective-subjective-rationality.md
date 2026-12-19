# Gilboa–Maccheroni–Marinacci–Schmeidler objective and subjective rationality

An incomplete objective preference that the decision maker can justify and a complete subjective preference used to act are linked by consistency and caution exactly when both come from one set of priors: unanimity for the first, maxmin for the second.

**Setting.** Work in the Anscombe–Aumann setting with states $S$, algebra $\Sigma$, convex consequence set $X$ and simple acts $\mathcal{F}$. Let $\succsim^{*}$ satisfy Bewley's axioms (preorder, independence, monotonicity, continuity, nondegeneracy, complete on constant acts). Let $\succsim^{\wedge}$ be a weak order satisfying monotonicity, continuity, nondegeneracy and independence with respect to constant acts. Consistency: $f\succsim^{*}g$ implies $f\succsim^{\wedge}g$. Caution: for $g\in\mathcal{F}$ and constant $x$, $g\not\succsim^{*}x$ implies $x\succsim^{\wedge}g$.

**Theorem (Gilboa, Maccheroni, Marinacci and Schmeidler 2010).** The pair satisfies consistency and caution if and only if there are a nonconstant affine $u:X\to\mathbb{R}$ and a nonempty closed convex set $C$ of priors such that $f\succsim^{*}g$ iff $\int u(f)\,dp\ge\int u(g)\,dp$ for all $p\in C$, and

$$
f\succsim^{\wedge}g\iff\min_{p\in C}\int u(f)\,dp\ge\min_{p\in C}\int u(g)\,dp.
$$

**Remark.** Given Bewley's representation $(u,C)$ of $\succsim^{*}$, consistency gives $I\ge\min_{C}$ for the certainty-equivalent functional $I$ of $\succsim^{\wedge}$, and caution gives $I\le\min_{C}$.

## Depends on

- [Bewley Knightian decision theory](bewley-knightian-decision-theory.md)

## Proof depends on

- [Bewley Knightian decision theory](bewley-knightian-decision-theory.md)

## Sources

- [Gilboa, Maccheroni, Marinacci and Schmeidler (2010), Objective and Subjective Rationality in a Multiple Prior Model, Econometrica 78](https://doi.org/10.3982/ecta8223)
