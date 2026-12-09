# Soundness of interval arithmetic and comparison guards

Abstract interval addition, subtraction, multiplication, and comparison guards are sound over-approximations of concrete integer semantics, with addition and subtraction optimal, while the non-relational box abstraction strictly loses linear relations between variables.

On the [integer interval domain](interval-abstract-domain-and-galois-connection.md) $\mathcal{I}(\mathbb{Z})$, take $\bot$ as absorbing for all binary arithmetic operations, and for nonempty intervals $[a, b], [c, d] \in \mathcal{I}(\mathbb{Z})$ define

$$
[a, b] +^\sharp [c, d] = [a + c,\, b + d], \qquad [a, b] -^\sharp [c, d] = [a - d,\, b - c],
$$

$$
[a, b] \times^\sharp [c, d] = \bigl[\min(ac, ad, bc, bd),\, \max(ac, ad, bc, bd)\bigr],
$$

using the extended-integer arithmetic conventions $n + (\pm\infty) = \pm\infty$, $(-\infty) + (-\infty) = -\infty$, $(+\infty) + (+\infty) = +\infty$, $-(+\infty) = -\infty$, $-(-\infty) = +\infty$, and $0 \cdot (\pm\infty) = 0$ (note that $+\infty + (-\infty)$ never occurs in $a + c$, $b + d$, $a - d$, or $b - c$ because $a, c < +\infty$ and $b, d > -\infty$). For a box environment $\rho \in \mathcal{I}(\mathbb{Z})^V \setminus \{\bot_V\}$, a variable $x \in V$, and a constant $c \in \mathbb{Z}$, define the strict-inequality guard transfer function $\mathrm{guard}^\sharp_{x < c}(\rho)$ by updating $\rho(x)$ to $\rho(x) \sqcap [-\infty, c - 1]$ (smashing to $\bot_V$ if the meet is $\bot$), and $\mathrm{guard}^\sharp_{x \ge c}(\rho)$ by updating $\rho(x)$ to $\rho(x) \sqcap [c, +\infty]$. Then:

1. **Soundness and optimality.** For every $\mathrm{op} \in \{+, -, \times\}$ and $I, J \in \mathcal{I}(\mathbb{Z})$, $\{x \mathbin{\mathrm{op}} y \mid x \in \gamma_{\mathcal{I}}(I),\; y \in \gamma_{\mathcal{I}}(J)\} \subseteq \gamma_{\mathcal{I}}(I \mathbin{\mathrm{op}^\sharp} J)$, with equality of the interval hull ($\alpha_{\mathcal{I}}$ of the concrete image equals $I \mathbin{\mathrm{op}^\sharp} J$) for $+^\sharp$ and $-^\sharp$; similarly $\{\sigma \in \gamma_V(\rho) \mid \sigma(x) < c\} = \gamma_V(\mathrm{guard}^\sharp_{x < c}(\rho))$ and $\{\sigma \in \gamma_V(\rho) \mid \sigma(x) \ge c\} = \gamma_V(\mathrm{guard}^\sharp_{x \ge c}(\rho))$.
2. **Loss of relational invariants.** For $|V| \ge 2$ with distinct $x, y \in V$, the diagonal state set $S = \{\sigma \mid \sigma(x) = \sigma(y) \in \{0, 1\}\}$ satisfies $\gamma_V(\alpha_V(S)) = \{\sigma \mid \sigma(x), \sigma(y) \in \{0, 1\}\} \supsetneq S$ (containing $(x = 0, y = 1)$), so the non-relational box domain cannot preserve $x = y$ across joins.

## Depends on

- [Interval abstract domain and Galois insertion](interval-abstract-domain-and-galois-connection.md)
- [The optimal abstraction is the most precise sound one](../../static-analysis/sound-optimal-and-complete-abstractions/the-optimal-abstraction-is-the-most-precise-sound.md)

## Proof depends on

- [Interval abstract domain and Galois insertion](interval-abstract-domain-and-galois-connection.md)
- [Soundness via abstraction or concretization](../../static-analysis/sound-optimal-and-complete-abstractions/soundness-via-abstraction-or-concretization.md)

## Sources

- P. Cousot and R. Cousot, "Abstract interpretation: a unified lattice model for static analysis of programs by construction or approximation of fixpoints", *Proceedings of the 4th ACM POPL*, 1977, pp. 238–252, Section 7, <https://doi.org/10.1145/512950.512973>
- A. Miné, *Tutorial on Static Inference of Numeric Invariants by Abstract Interpretation*, Foundations and Trends in Programming Languages 4(3–4):120–372, 2017, Sections 4.2.2–4.2.4, <https://doi.org/10.1561/2500000034>
