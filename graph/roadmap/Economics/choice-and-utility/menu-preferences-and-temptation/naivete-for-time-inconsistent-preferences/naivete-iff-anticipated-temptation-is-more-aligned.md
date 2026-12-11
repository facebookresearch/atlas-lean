# Naivete is anticipated temptation more aligned with commitment utility

*Setting.* Let $C$ be a compact metrizable space of outcomes, $\Delta(C)$ the set of Borel probability measures on $C$, and $\mathcal K$ the family of nonempty compact subsets of $\Delta(C)$ (menus). An *expected-utility function* is a continuous $u : \Delta(C) \to \mathbb R$ with $u(\alpha p + (1-\alpha) q) = \alpha u(p) + (1-\alpha) u(q)$; it is *nontrivial* if it is not constant; $u \approx v$ means $u$ is a positive affine transformation of $v$; and $B_u(x) = \arg\max_{p \in x} u(p)$. The primitives are a preference $\succsim$ on $\mathcal K$ and a choice function $\mathsf{ch} : \mathcal K \to \Delta(C)$. A *Strotz representation* of $(\succsim, \mathsf{ch})$ is a triple $(u, v, \hat v)$ of nontrivial expected-utility functions such that $U(x) = \max_{p \in B_{\hat v}(x)} u(p)$ represents $\succsim$ and $\mathsf{ch}(x) \in B_u(B_v(x))$ for every menu $x$. The individual is *naive* if $x \succsim \{\mathsf{ch}(x)\}$ for every menu $x$, and *sophisticated* if $x \sim \{\mathsf{ch}(x)\}$ for every menu $x$. For expected-utility functions $u, v, \hat v$, $\hat v$ is *more $u$-aligned* than $v$, written $\hat v \gg_u v$, if $\hat v \approx \alpha u + (1-\alpha) v$ for some $\alpha \in [0, 1]$ or $v \approx -u$.

**Theorem.** If $(\succsim, \mathsf{ch})$ has a Strotz representation $(u, v, \hat v)$, then the individual is naive if and only if $\hat v \gg_u v$, and sophisticated if and only if $\hat v \approx v$.

## Expansion

Statement prerequisites:

None beyond the definitions on this page.

## Sources

- D. S. Ahn, R. Iijima, Y. Le Yaouanq and T. Sarver, "Behavioural characterizations of naivete for time-inconsistent preferences", *Review of Economic Studies* 86(6) (2019), 2319–2355, <https://doi.org/10.1093/restud/rdy076>, Section 3.1 (primitives: outcomes, lotteries, menus, expected-utility functions, $\approx$, $B_u$, the preference and the choice function), Section 3.2 (Definition 1, naive and sophisticated; Definition 2, Strotz representation; Definition 3, more $u$-aligned; Theorem 1). The source writes both the outcome space and the choice function as $C$; the page writes the choice function as $\mathsf{ch}$.
