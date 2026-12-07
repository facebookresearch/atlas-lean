# A sufficient condition for a regular affine process to be conservative

Let $X$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$ with
[admissible parameters](admissible-parameters-of-an-affine-process.md) $(a, \alpha, b, \beta, c, \gamma, m, \mu)$, write $\xi = (\eta, \zeta) \in \mathbb{R}^m \times \mathbb{R}^n$, and let $R^Y$ be the map of
the [admissible form of its functional characteristics](admissible-form-of-the-functional-characteristics.md). Suppose

$$
\int_{D\setminus\{0\}}\bigl(|\eta| \wedge |\eta|^2\bigr)\,\mu_i(d\xi) < \infty\qquad\text{for every } i \in I = \{1, \dots, m\} .
$$

Then $R^Y(v, w)$ is locally Lipschitz continuous in $v \in \mathbb{C}_-^m$, uniformly for $w$ in compact subsets of $i\mathbb{R}^n$. If moreover $c = 0$ and $\gamma = 0$, then $X$ is conservative:
$p_t(x, D) = 1$ for all $t \ge 0$ and $x \in D$.

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)
- [Admissible form of the functional characteristics of a regular affine process](admissible-form-of-the-functional-characteristics.md)

## Proof depends on

- [Conservativeness of a regular affine process](conservativeness-of-a-regular-affine-process.md)

## Proof outline

The source proves this as Lemma 9.2. A proof must establish, as derived arguments: that under the integrability condition the partial derivatives $\nabla_IR^Y_i$ exist and
are continuous on $\mathbb{C}_-^m \times i\mathbb{R}^n$, by differentiating the jump integrals of $R^Y_i$ under the integral sign as in the source's Lemma 5.3, which gives the local Lipschitz
property; and that with $\gamma = 0$, so that $R^Y(0, 0) = 0$, the problem $\partial_tg = \mathrm{Re}\,R^Y(g, 0)$, $g(0) = 0$, then has the unique solution $g \equiv 0$, after which the linked
criterion applies.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 9, Lemma 9.2 and its proof. Read in the publisher's open-access copy (Project Euclid).
