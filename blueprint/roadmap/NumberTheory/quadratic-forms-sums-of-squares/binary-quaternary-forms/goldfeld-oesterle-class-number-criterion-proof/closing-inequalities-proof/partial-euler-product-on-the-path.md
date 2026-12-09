# The partial Euler product on the path $\Delta$

Let $-d$ be a fundamental discriminant with $d > 4$, $K = \mathbb{Q}(\sqrt{-d})$ and $h = h(-d)$; let $M$, $\gamma$, $\Psi$
and $G = \prod_p G_p$ be as in [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), with
$G(U, s) = \prod_{p < U} G_p(s)$. Let $U > 1$, $V = (d/4)^{1/h}$, $P(d)$ the set of primes dividing $d$ other than the largest
one, and $P_U(d) = \{p \in P(d) : p < U\}$. Let $\Delta$ be the path of the evaluation of $J(U)$, with $0 < \eta \le 1/4$. Suppose that every prime $p < U$ is either in $P_U(d)$, with $G_p(s) = (1 + \alpha_p p^{-s})(1 + \beta_p p^{-s})$, or
satisfies $G_p = 1$, or is at least $V$, and that at most one prime $p < U$ outside $P_U(d)$ has $G_p \not\equiv 1$ (every such prime being at least $V$). Suppose $V > 1$.

**Lemma.** For every $s$ with $\operatorname{Re} s \ge 3/4$,

$$|G(U, s)| \le \alpha_4 \prod_{p \in P_U(d)} (1 - p^{-1/4})^{-2} \, |G(U, 1)|, \qquad \alpha_4 = (1 + V^{-1/2})^2/(1 - V^{-1/4})^4;$$

in particular, as $\operatorname{Re} s \ge 1 - \eta \ge 3/4$ on $\Delta$,
$\sup_{s \in \Delta} |G(U, s)|/|G(U, 1)| \le \alpha_4 \prod_{p \in P_U(d)} (1 - p^{-1/4})^{-2}$ (Oesterlé's (3.5.4)).

This form is stronger than Oesterlé's (3.5.4), a supremum over $\Delta$.

Oesterlé prints the product in (3.5.4) over $P(d)$ (p. 318); this page takes the primes of $P(d)$ below $U$, $G(U, \cdot)$ being the product of the $G_p$ with $p < U$ only.

## Proof

For $p \in P_U(d)$ and $\operatorname{Re} s \ge 3/4$, $|G_p(s)| \le (1 + p^{-1/4})^2$ and $|G_p(1)| \ge (1 - p^{-1/2})^2$, whose ratio is
at most $(1 - p^{-1/4})^{-2}$; at the possible prime $p \ge V$, (C2) bounds $|G_p(s)|/|G_p(1)|$ by $\alpha_4$.

## Depends on

- [Oesterlé's fundamental identity](../../../../zeta-l-functions/dirichlet-l-functions/oesterl-s-fundamental-identity/oesterle-fundamental-identity.md), for $G_p$ and $G(U, s)$

## Sources

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84,
  exposé 631, Astérisque 121–122 (1985), 309–323, §3.5 (pp. 318–319),
  [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/): (3.5.4)
- `MetaMathlibExt.OesterleFundamentalIdentity.norm_partialEuler_le_of_three_quarters_le`, `MathlibExt/NumberTheory/LSeries/OesterlePathBound.lean` at commit `318818235c2ad117413fb337069da2550ba04241`.
