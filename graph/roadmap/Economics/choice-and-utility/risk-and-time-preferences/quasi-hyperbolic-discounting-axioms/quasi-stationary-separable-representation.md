# Axiomatization of quasi-stationary discounted utility

*Setting.* Let $C$ be a connected separable topological space of consumption levels and $T = \{0, 1, 2, \dots\}$. Streams are elements of $C^T$; $c \in C$ also denotes the constant stream $(c, c, \dots)$; for $a, b \in C$ and a stream $x$, $ax = (a, x_0, x_1, \dots)$ and $abx = (a, b, x_0, x_1, \dots)$; for streams $x, y$ and $T' \in T$, $x_{T'} y = (x_0, \dots, x_{T'}, y_{T'+1}, y_{T'+2}, \dots)$. A stream is *ultimately constant* if it equals $x_{T'} c$ for some $T'$ and $c \in C$; $X_{T'}$ is the set of streams $x_{T'} c$, topologized as $C^{T'+1}$. Let $\succsim$ be a preference on a set $\mathcal F \subseteq C^T$ containing all ultimately constant streams, with $\succ$ and $\sim$ its strict and indifference parts.

The axioms, for all $a, b, c, d, e, e', c' \in C$ and streams $x, y, z, z' \in \mathcal F$:

1. Weak order: $\succsim$ is complete and transitive.
2. Sensitivity: there are $e, c, c' \in C$ and $x \in \mathcal F$ with $cx \succ c'x$ and $ecx \succ ec'x$.
3. Initial separability: $abz \succ cdz$ iff $abz' \succ cdz'$; $eabz \succ ecdz$ iff $eabz' \succ ecdz'$; and $ex \succ ey$ iff $e'x \succ e'y$.
4. Quasi-stationarity: $ecx \succ ecy$ iff $ex \succ ey$.
5. Constant equivalence: for every $x \in \mathcal F$ there is $c \in C$ with $x \sim c$.
6. Finite continuity: for every $T'$ and $x \in X_{T'}$, the sets $\{y \in X_{T'} : y \succ x\}$ and $\{y \in X_{T'} : y \prec x\}$ are open in $X_{T'}$.
7. Tail continuity: if $x \succ c$, there is $\tau$ with $x_{T'} c \succ c$ for all $T' \ge \tau$; if $x \prec c$, there is $\tau$ with $x_{T'} c \prec c$ for all $T' \ge \tau$.

**Theorem.** Axioms 1–7 are sufficient for a representation: if the preference $\succsim$ satisfies them, there are nonconstant continuous $u, v : C \to \mathbb R$ and $0 < \delta < 1$ such that $\succsim$ is represented on $\mathcal F$ by $x \mapsto u(x_0) + \sum_{t=1}^\infty \delta^t v(x_t)$. Conversely, a preference with such a representation satisfies Axioms 1–7 when every $x \in \mathcal F$ has a constant equivalent, that is, some $c \in C$ with $x \sim c$, and when some $c, c' \in C$ satisfy both $u(c) > u(c')$ and $v(c) > v(c')$. This converse is derived here.

## Depends on

None beyond the definitions on this page.

## Sources

- J. L. Montiel Olea and T. Strzalecki, "Axiomatization and measurement of quasi-hyperbolic discounting", *Quarterly Journal of Economics* (2014), advance-access pagination 1–51, <https://doi.org/10.1093/qje/qju017>, Section II.A (consumption space, streams and their notation, ultimately constant streams, the domain $\mathcal F$), Section II.B (representation (4), Axioms 1–7, Theorem 1). 7–8 of the advance-access version. The page writes the domain of $u, v$ as $C$, as in the source's preliminaries.
