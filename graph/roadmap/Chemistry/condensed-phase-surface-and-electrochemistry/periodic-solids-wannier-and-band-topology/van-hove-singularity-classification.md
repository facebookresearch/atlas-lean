# Van Hove Singularity Theorem for Band Densities of States

The density of states of a smooth periodic band is smooth away from critical values, the topology of the Brillouin torus forces critical points of every Morse index, and near each non-degenerate critical point the density of states has a universal logarithmic or square-root singularity.

Let $d \in \{2, 3\}$, let $\mathbb{T}^d = \mathbb{R}^d/2\pi\mathbb{Z}^d$ with Lebesgue measure $dk$ on a fundamental domain, and let $E : \mathbb{T}^d \to \mathbb{R}$ be $C^{\infty}$. Define the density of states $g$ as the density of the push-forward of $dk$ under $E$, so that for continuous $\varphi$

$$
\int_{\mathbb{T}^d}\varphi(E(k))\,dk = \int_{\mathbb{R}}\varphi(\varepsilon)\,g(\varepsilon)\,d\varepsilon, \qquad g(\varepsilon) = \int_{\{E = \varepsilon\}}\frac{dS}{\lvert\nabla E\rvert}\ \text{ for regular values } \varepsilon .
$$

1. (Regularity.) $g$ is $C^{\infty}$ on the open set of regular values of $E$.
2. (Morse theory.) If $E$ is a Morse function, then for each $0 \le j \le d$ the number of critical points of index $j$ is at least $\binom{d}{j}$.
3. (Local forms.) Let $E$ be a Morse function, let $\varepsilon_c$ be a critical value attained at exactly one critical point $k_c$, let $D = \det\nabla^2E(k_c) \ne 0$, and let $j$ be the index of $k_c$. There are a function $r$ that is continuous near $\varepsilon_c$ and a constant $c_0$ such that, for $\varepsilon$ near $\varepsilon_c$:
   - if $d = 2$ and $j \in \{0, 2\}$, then $g(\varepsilon) = r(\varepsilon) + \frac{2\pi}{\sqrt{\lvert D\rvert}}\,\mathbf{1}[\pm(\varepsilon - \varepsilon_c) > 0]$, with the sign $+$ for $j = 0$ and $-$ for $j = 2$ (a jump);
   - if $d = 2$ and $j = 1$, then $g(\varepsilon) = \frac{2}{\sqrt{\lvert D\rvert}}\ln\frac{1}{\lvert\varepsilon - \varepsilon_c\rvert} + r(\varepsilon)$ for $\varepsilon \ne \varepsilon_c$ (a logarithmic divergence);
   - if $d = 3$, with $\beta = 4\sqrt{2}\,\pi/\sqrt{\lvert D\rvert}$ and $s_{\pm}(x) = \sqrt{\max(\pm x, 0)}$ for $x = \varepsilon - \varepsilon_c$, then $g(\varepsilon) = c_0 + \beta\,s_{+}(x) + O(\lvert x\rvert)$ for $j = 0$, $g(\varepsilon) = c_0 - \beta\,s_{-}(x) + O(\lvert x\rvert)$ for $j = 1$, $g(\varepsilon) = c_0 - \beta\,s_{+}(x) + O(\lvert x\rvert)$ for $j = 2$, and $g(\varepsilon) = c_0 + \beta\,s_{-}(x) + O(\lvert x\rvert)$ for $j = 3$.

## Context

Van Hove singularities are the sharp features of electronic and phonon densities of states seen in optical absorption, photoemission, specific heat and tunneling spectra. Their forced existence and universal shapes follow from the topology of the Brillouin torus alone, independent of the details of the crystal.

## Depends on

None.

## Proof depends on

None.

## Expansion

Regularity at regular values follows from the coarea formula and the implicit function theorem, which make the level sets smooth compact hypersurfaces varying smoothly with $\varepsilon$. The Morse inequalities give $c_j \ge b_j(\mathbb{T}^d) = \binom{d}{j}$, using the Betti numbers of the torus from the Künneth formula. For the local forms, the Morse lemma gives coordinates near $k_c$ in which $E = \varepsilon_c + \sum_i \pm y_i^2$, with Jacobian $\sqrt{2^d/\lvert D\rvert}$ at $k_c$; the singular parts are computed exactly for quadratic forms, for instance by convolving the one-dimensional densities $\sqrt{2/(a\varepsilon)}$ of $\frac{a}{2}y^2$, and the remainder from the Jacobian's variation and from regions away from $k_c$ is continuous, respectively $O(\lvert x\rvert)$ in $d = 3$. Prerequisites include the coarea formula on manifolds, the Morse lemma with control of the Jacobian, the Morse inequalities with torus Betti numbers, and explicit asymptotics of densities of quadratic forms.

## Sources

- [L. Van Hove, The occurrence of singularities in the elastic frequency distribution of a crystal, Phys. Rev. 89 (1953) 1189–1193](https://doi.org/10.1103/PhysRev.89.1189)
