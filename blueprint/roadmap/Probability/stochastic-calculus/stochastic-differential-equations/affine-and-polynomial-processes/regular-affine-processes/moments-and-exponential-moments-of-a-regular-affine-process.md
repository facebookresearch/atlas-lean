# Moments and exponential moments of a regular affine process

Let $X$ be a [regular affine process](regular-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$, $d = m + n$, with transition kernels $(p_t)$ and exponents $\phi$, $\psi$
as in the definition of an [affine Markov process](affine-markov-process.md), and suppose $X$ is conservative: $p_t(x, D) = 1$ for all $t \ge 0$ and $x \in D$. Let $t \ge 0$.

1. Let $k \ge 1$ and $1 \le l \le d$. If the derivatives $\partial_{\lambda_l}^{2k}\phi(t, i\lambda)|_{\lambda=0}$ and $\partial_{\lambda_l}^{2k}\psi(t, i\lambda)|_{\lambda=0}$ (componentwise, $\lambda \in \mathbb{R}^d$) exist, then
   $\mathbb E^x[(X^l_t)^{2k}] < \infty$ for every $x \in D$.
2. Let $W \subseteq \mathbb{C}^d$ be an open convex neighbourhood of $0$, and suppose $\phi(t, \cdot)$ and $\psi(t, \cdot)$, restricted to $W \cap i\mathbb{R}^d$, extend to holomorphic functions on $W$, still
   written $\phi(t, \cdot)$ and $\psi(t, \cdot)$. Then $\mathbb E^x[e^{\langle q, X_t\rangle}] < \infty$ for every $q \in W \cap \mathbb{R}^d$ and $x \in D$, and

$$
\mathbb E^x\bigl[e^{\langle u, X_t\rangle}\bigr] = e^{\phi(t, u) + \langle\psi(t, u), x\rangle}\qquad\text{for all } x \in D \text{ and } u \in W \text{ with } \mathrm{Re}\,u \in W \cap \mathbb{R}^d .
$$

## Depends on

- [Regular affine process](regular-affine-process.md)
- [Affine Markov process](affine-markov-process.md)

## Proof depends on

- [Moments of a finite measure from derivatives of its characteristic function](moments-from-derivatives-of-a-characteristic-function.md)
- [Exponential moments of a finite measure are holomorphic on a strip](exponential-moments-of-a-finite-measure-on-a-strip.md)
- [Exponential moments of a finite measure from an analytic characteristic function](exponential-moments-from-an-analytic-characteristic-function.md)

## Proof outline

The source proves this by combining Lemmas A.1, A.2 and A.4, applied for fixed $x$ to the probability measure $\nu = p_t(x, \cdot)$ on $\mathbb{R}^d \supseteq D$, whose characteristic function is
$g(\lambda)$ $= e^{\phi(t, i\lambda) + \langle\psi(t, i\lambda), x\rangle}$. A proof must establish, as derived arguments:

- for item 1, that the existence of the stated derivatives of $\phi$ and $\psi$ at $\lambda = 0$ gives the existence of $\partial_{\lambda_l}^{2k}g(0)$, by the chain rule for the exponential of the
  affine combination, after which the first linked result applies;
- for item 2, with $G(u) = e^{\phi(t, u) + \langle\psi(t, u), x\rangle}$ holomorphic on $W$: the third linked result gives $W \cap \mathbb{R}^d \subseteq V$ and $h = G$ on a polydisc about $0$; the second
  gives that $h$ is holomorphic on the strip $\{\mathrm{Re}\,u \in V^\circ\}$, which contains $W \cap \{\mathrm{Re}\,u \in W \cap \mathbb{R}^d\}$ because $W \cap \mathbb{R}^d$ is open in $\mathbb{R}^d$; and $h = G$ on that
  convex, hence connected, open set by the identity theorem for holomorphic functions of several variables, which is not linked from this page.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Theorem 2.16 and its proof. Read in the publisher's open-access copy (Project Euclid).
