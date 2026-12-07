# Conservativeness of a regular affine process

Let $X = (Y, Z)$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with transition kernels $(p_t)$ and
[admissible parameters](admissible-parameters-of-an-affine-process.md) $(a, \alpha, b, \beta, c, \gamma, m, \mu)$, and let $R^Y$ be the map of the
[admissible form of its functional characteristics](admissible-form-of-the-functional-characteristics.md). Call $X$ *conservative* if $p_t(x, D) = 1$ for all $t \ge 0$ and $x \in D$.
Consider the initial value problem for a continuously differentiable $g : \mathbb{R}_+ \to \mathbb{R}_-^m$, $\mathbb{R}_- = (-\infty, 0]$,

$$
\partial_tg(t) = \mathrm{Re}\,R^Y(g(t), 0),\qquad g(0) = 0 .
$$

1. If $c = 0$, $\gamma = 0$ and $g \equiv 0$ is the only $\mathbb{R}_-^m$-valued solution, then $X$ is conservative.
2. If $X$ is conservative, then $c = 0$, $\gamma = 0$, and there is no solution $g$ with $g(t) \in (-\infty, 0)^m$ for all $t > 0$.

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)
- [Admissible form of the functional characteristics of a regular affine process](admissible-form-of-the-functional-characteristics.md)

## Proof depends on

- [The exponents of a regular affine process solve the generalized Riccati equations](exponents-of-a-regular-affine-process-solve-the-riccati-equations.md)
- [Solutions of the generalized Riccati equations](solutions-of-the-generalized-riccati-equations.md)

## Proof outline

The source proves this as Proposition 9.1. A proof must establish, as derived arguments:

- that $X$ is conservative if and only if $\phi(t, 0) = 0$ and $\psi(t, 0) = 0$ for all $t$, and, since $\phi(t, (v, 0))$ and $\psi(t, (v, 0))$ are real for $v \in \mathbb{R}_-^m$, if and only if
  $\mathrm{Re}\,\phi(t, (v, 0)) \to 0$ and $\mathrm{Re}\,\psi(t, (v, 0)) \to 0$ as $v \to 0$ in $\mathbb{R}_-^m$, for every $t$;
- item 1: with $c = 0$ and $\gamma = 0$, $\mathrm{Re}\,\psi(\cdot, (v, 0))$ converges as $v \to 0$ to an $\mathbb{R}_-^m$-valued solution of the problem above, which is $0$ by hypothesis;
- item 2: $\mathrm{Re}\,F(v, 0) \le -c$ for $v \in \mathbb{R}_-^m$ by the admissibility conditions, so $\mathrm{Re}\,\phi(t, (v, 0)) \le -ct$, which with the Riccati equations forces $c = 0$ and $\gamma = 0$;
  and a solution with values in $(-\infty, 0)^m$ for $t > 0$ satisfies $g(t + s) = \mathrm{Re}\,\psi(s, (g(t), 0))$ by the uniqueness of the Riccati solutions, so letting $t \to 0$ gives
  $\mathrm{Re}\,\psi(s, 0) = g(s) \ne 0$, contradicting conservativeness.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 9, Proposition 9.1 and its proof; solutions of the initial value problem are continuously differentiable, as for the generalized Riccati equations in its Section 6. Read in the publisher's open-access copy (Project Euclid).
