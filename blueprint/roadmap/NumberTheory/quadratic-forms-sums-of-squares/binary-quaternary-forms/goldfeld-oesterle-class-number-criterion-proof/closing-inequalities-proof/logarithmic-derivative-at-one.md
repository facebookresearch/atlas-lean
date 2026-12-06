# The logarithmic derivative at $1$ of the partial Euler product

Let $-d$ be a fundamental discriminant with $d > 4$, $K = \mathbb{Q}(\sqrt{-d})$ and $h = h(-d)$; let $M$, $\gamma$, $\Psi$
and $G = \prod_p G_p$ be as in [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), with
$G(U, s) = \prod_{p < U} G_p(s)$. Let $U > 1$, $V = (d/4)^{1/h}$, $P(d)$ the set of primes dividing $d$ other than the largest
one, and $P_U(d) = \{p \in P(d) : p < U\}$. Suppose that every prime $p < U$ is either in $P_U(d)$, with $G_p(s) = (1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})$, or
satisfies $G_p = 1$, or is at least $V$, and that at most one prime $p < U$ outside $P_U(d)$ has $G_p \not\equiv 1$ (every such prime being at least $V$). Suppose $V \ge e^2$.

**Lemma.** $\operatorname{Re}\bigl(G'(U, 1)/G(U, 1)\bigr) \ge \sum_{p \in P_U(d)} \operatorname{Re}\bigl(G_p'(1)/G_p(1)\bigr) - \alpha_3$ with
$\alpha_3 = 4V^{-1/2} \log V/(1 - V^{-1})$ (Oesterlé's (3.5.3)).

Oesterlé prints the sum in (3.5.3) over $P(d)$ (p. 318); this page takes the primes of $P(d)$ below $U$, $G(U, \cdot)$ being the product of the $G_p$ with $p < U$ only.

## Proof

The logarithmic derivative of the finite product is the sum of those of its factors; the factors with $G_p = 1$
contribute $0$. At the possible prime $p \ge V$, (C2) gives $|G_p'(1)/G_p(1)| \le 4p^{-1/2} \log p/(1 - p^{-1})$, and
$x \mapsto x^{-1/2} \log x/(1 - x^{-1})$ is decreasing for $x \ge e^2$.

## Depends on

- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for $G_p$ and $G(U, s)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): (3.5.3); the condition $V \ge e^2$ is made explicit here
