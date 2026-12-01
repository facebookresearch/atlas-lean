# Two-term narrow escape time with several windows in a planar domain

Let $\Omega \subset \mathbb{R}^2$ be a bounded domain with smooth boundary and area $|\Omega|>0$. As explicit page
domains, take $N\ge1$ an integer, $D>0$, fixed $l_j>0$ and distinct fixed centers, and $\varepsilon\to0^+$ small enough
that $0<\varepsilon l_j/4<1$ and the arcs are disjoint. On its boundary place $N$ well-separated absorbing arcs $\partial\Omega_{\varepsilon_j}$ of length $\varepsilon l_j$ ($l_j = O(1)$) centred at $x_j \in \partial\Omega$, the rest of the boundary being reflecting, and let $v$ and $\bar v$ be the [mean first passage time and its spatial average](mean-first-passage-time-to-small-absorbing-windows.md) for diffusion coefficient $D$. Let $G(x; x_j)$ be the surface Neumann Green's function, the unique solution of

$$\Delta G = \frac{1}{|\Omega|} \ \text{in } \Omega, \quad \partial_n G = 0 \ \text{on } \partial\Omega \setminus \{x_j\}, \quad G(x; x_j) \sim -\frac{1}{\pi}\log|x - x_j| + R(x_j; x_j) \ \text{as } x \to x_j, \quad \int_\Omega G\,dx = 0,$$

and set $G_{ij} = G(x_i; x_j)$ for $i \ne j$, $G_{jj} = R(x_j; x_j)$, $d_j = l_j/4$, $\mu_j = -1/\log(\varepsilon d_j)$, $\bar\mu = N^{-1}\sum_j \mu_j$ and

$$p_w(x_1, \dots, x_N) = \sum_{i=1}^N \sum_{j=1}^N \mu_i \mu_j G_{ij}.$$

**Result (Pillay, Ward, Peirce and Kolokolnikov 2010, Principal Result 2.2; formal matched asymptotics).** For $\varepsilon \ll 1$,

$$\bar v \sim \frac{|\Omega|}{N D \pi \bar\mu} + \frac{|\Omega|}{N^2 D \bar\mu^2}\, p_w(x_1, \dots, x_N) + O(|\mu|),$$

where $O(|\mu|^p)$ denotes terms proportional to $\mu_j^p$. In the outer region $|x - x_j| \gg O(\varepsilon)$, $v(x) \sim -\pi \sum_i A_i G(x; x_i) + \bar v$ with

$$A_j \sim \frac{|\Omega|\mu_j}{N D \pi \bar\mu}\left(1 - \pi\sum_{i=1}^N \mu_i G_{ij} + \frac{\pi}{N\bar\mu}\,p_w(x_1, \dots, x_N)\right) + O(|\mu|^2).$$

For one arc of length $2\varepsilon$ ($d = 1/2$) this reduces to

$$\bar v \sim \frac{|\Omega|}{D\pi}\left[-\log\frac{\varepsilon}{2} + \pi R(x_1; x_1)\right].$$

Hence, to this order, the average MFPT is smallest for arrangements of the arcs that minimize the discrete energy $p_w$.

## Context

Principal Result 2.1 of the same paper gives the version that sums all logarithmic terms: $A = (A_1, \dots, A_N)^T$ solves an $N \times N$ linear system built from the diagonal matrix $U = \operatorname{diag}(\mu_j)$ and the Green's matrix $\mathcal{G} = (G_{ij})$, leaving an error transcendentally small in $\varepsilon$; the two-term result above is its expansion for small $\mu_j$.

## Depends on

- [Mean first passage time to small absorbing windows](mean-first-passage-time-to-small-absorbing-windows.md)

## Proof depends on

- [Mean first passage time to small absorbing windows](mean-first-passage-time-to-small-absorbing-windows.md)

## Expansion

The source obtains the result by matched asymptotics: an inner problem near each arc with far field $A_j[\log|y| - \log d_j]$, an outer problem with logarithmic singularities $v \sim A_j/\mu_j + A_j\log|x - x_j|$ (Eq. (2.4b)), the representation $v = -\pi\sum_i A_i G(x; x_i) + \chi$ and the linear system (2.8)–(2.9). Missing for a ready node: a page for the surface Neumann Green's function of a smooth planar domain (existence, uniqueness with the stated normalization, and the regular part $R$), and an error analysis of the expansion, which the source does not give.

## Sources

- S. Pillay, M. J. Ward, A. Peirce and T. Kolokolnikov, "An asymptotic analysis of the mean first passage time for narrow escape problems: Part I: Two-dimensional domains", *Multiscale Modeling & Simulation* 8(3) (2010), 803–835, <https://doi.org/10.1137/090752511>. Edition read: an author-hosted copy of the published version; Section 2, Eqs. (2.3)–(2.10), Principal Result 2.1 (Eqs. (2.11a)–(2.11c)), Principal Result 2.2 (Eqs. (2.12a)–(2.13)) and Eq. (2.14), read from the typeset copy, journal pages 807–810.
