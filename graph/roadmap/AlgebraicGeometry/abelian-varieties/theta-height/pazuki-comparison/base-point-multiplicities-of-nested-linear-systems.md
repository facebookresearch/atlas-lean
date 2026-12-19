# Base-point multiplicities of nested linear systems

Let $K$ be a number field, $S = \operatorname{Spec} \mathcal{O}_K$, $\pi \colon \mathcal{X} \to S$
and $\overline{\mathcal{L}}$ as for the
[base-point multiplicities](base-point-multiplicities.md), and let $\mathcal{F} \subset
\mathcal{F}' \subset \pi_* \mathcal{L}$ be vector bundles on $S$ such that the sections in
$\mathcal{F}_K$ generate $\mathcal{L}_K$. Let $P$ be a section of $\pi$. Then for every nonzero
prime ideal $\mathfrak{p}$ of $\mathcal{O}_K$

$$0 \le \beta_{\mathfrak{p}}(\mathcal{L}, \mathcal{F}', P) \le \beta_{\mathfrak{p}}(\mathcal{L},
\mathcal{F}, P),$$

and if moreover $\mathcal{F}'_K = \mathcal{F}_K$, then

$$\sum_{\mathfrak{p}} \beta_{\mathfrak{p}}(\mathcal{L}, \mathcal{F}, P) \log N\mathfrak{p} -
\sum_{\mathfrak{p}} \beta_{\mathfrak{p}}(\mathcal{L}, \mathcal{F}', P) \log N\mathfrak{p} \le \log
\# (\mathcal{F}' / \mathcal{F}).$$

Pazuki writes $m_{\mathfrak{p}}(\mathcal{F}, \mathcal{L}, P)$ for $\beta_{\mathfrak{p}}(\mathcal{L},
\mathcal{F}, P)$ in the second inequality, his (12), and $\deg(\mathcal{F}' / \mathcal{F})$ for
$\log \# (\mathcal{F}' / \mathcal{F})$.

Pazuki's proof: $\mathcal{F} \subset \mathcal{F}'$ gives $\mathcal{B}_{\mathcal{F}'} \subset
\mathcal{B}_{\mathcal{F}}$, hence the second inequality of the first display; the first holds as the
$\beta_{\mathfrak{p}}$ are lengths. For the second display, suppose first that $\mathcal{F}' /
\mathcal{F} \cong \mathcal{O}_K / \mathfrak{p}_0$ for a nonzero prime $\mathfrak{p}_0$. Away from
$\mathfrak{p}_0$ the two base-point subschemes agree, so $\beta_{\mathfrak{p}}(\mathcal{L},
\mathcal{F}, P) = \beta_{\mathfrak{p}}(\mathcal{L}, \mathcal{F}', P)$ for $\mathfrak{p} \ne
\mathfrak{p}_0$, and it suffices to show $\beta_{\mathfrak{p}_0}(\mathcal{L}, \mathcal{F}, P) \le
\beta_{\mathfrak{p}_0}(\mathcal{L}, \mathcal{F}', P) + 1$. Take $s \in \mathcal{F}'$ with nonzero
class in $\mathcal{F}' / \mathcal{F}$, $\sigma$ the corresponding global section of $\mathcal{L}$,
and $\alpha \in \mathfrak{p}_0 \setminus \mathfrak{p}_0^2$. Then
$\mathcal{I}_{\mathcal{B}_{\mathcal{F}}} \mathcal{L} + \mathcal{O}_{\mathcal{X}} \sigma =
\mathcal{I}_{\mathcal{B}_{\mathcal{F}'}} \mathcal{L}$ and $\alpha s \in \mathcal{F}$, so $\alpha
\mathcal{I}_{\mathcal{B}_{\mathcal{F}'}} \mathcal{L} \subset \mathcal{I}_{\mathcal{B}_{\mathcal{F}}}
\mathcal{L}$, which gives $\mathcal{I}_{\mathcal{B}_{\mathcal{F}'}} \cdot
\mathcal{I}_{\mathcal{X}_{\mathfrak{p}_0}} \subset \mathcal{I}_{\mathcal{B}_{\mathcal{F}}}$ near the
fibre $\mathcal{X}_{\mathfrak{p}_0}$, hence on $\mathcal{X}$, and the bound follows by pulling back
along $P$. In general, a composition series $\mathcal{F} = \mathcal{F}_0 \subsetneq \dots \subsetneq
\mathcal{F}_n = \mathcal{F}'$ has quotients $\mathcal{F}_i / \mathcal{F}_{i-1} \cong \mathcal{O}_K
/ \mathfrak{p}_i$ by the Jordan–Hölder theorem for the finite $\mathcal{O}_K$-module $\mathcal{F}' /
\mathcal{F}$, and $\sum_i \log N\mathfrak{p}_i = \log \# (\mathcal{F}' / \mathcal{F})$; adding the
bounds for the steps gives the second display.

## Depends on

- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for the
  base-point subschemes and the $\beta_{\mathfrak{p}}$

## Proof depends on

- [Base-point multiplicities of a hermitian linear system](base-point-multiplicities.md), for the
  ideal sheaves $\mathcal{I}_{\mathcal{B}_{\mathcal{F}}}$

## Sources

- F. Pazuki, *Theta height and Faltings height*, Bull. Soc. Math. France 140 (2012), 19–49,
  <https://doi.org/10.24033/bsmf.2623>: Proposition 4.2, p. 36, with its proof, pp. 36–37; the
  numbering agrees with arXiv:0907.1458v2. (not read; unverified)
