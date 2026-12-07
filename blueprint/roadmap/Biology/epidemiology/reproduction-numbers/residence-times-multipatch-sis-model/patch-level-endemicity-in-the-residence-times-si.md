# Patch-level endemicity in the residence-times SIS patch model

This page is about a single patch of an $n$-patch SIS model in which the residents of each patch spend fixed fractions of their time in every patch. It asks when the time that a patch's residents spend in other patches makes the disease persist in their patch, or die out there.

**Model.** Residents of patch $i \in \{1, \dots, n\}$ have births $b_i$, deaths $d_i$ and recovery $\gamma_i$, with no disease deaths, so $N_i = S_i + I_i \to b_i/d_i$. Here $S_i$ and $I_i$ are the susceptible and the infected residents of patch $i$, and $N_i$ is their total. They spend the fraction $p_{ij} \in [0,1]$ of their time in patch $j$. The **residence-times matrix** $\mathbb{P} = (p_{ij})$ satisfies (HP1) every column has a positive entry and (HP2) every row sums to $1$. Patch $j$ carries an environmental risk $\beta_j$ per unit time. The effective population present in patch $j$ is $\sum_kp_{kj}N_k$, of which $\sum_kp_{kj}I_k$ is infected, so the incidence on patch-$i$ susceptibles is $\sum_j\beta_j\,p_{ij}S_i\,\frac{\sum_kp_{kj}I_k}{\sum_kp_{kj}N_k}$. On the limiting population sizes, with $\bar N = (b_i/d_i)_i$, $\tilde N = \mathbb{P}^{t}\bar N$ and $\mathcal{B} = (\beta_j)_j$, the infected vector $I = (I_i)_i$ obeys

$$
\dot I = \mathrm{diag}(\bar N - I)\,\mathbb{P}\,\mathrm{diag}(\mathcal{B})\,\mathrm{diag}(\tilde N)^{-1}\mathbb{P}^{t}I - \mathrm{diag}(d + \gamma)I
$$

on the invariant box $0 \le I \le \bar N$.

**Notation.** $\mathbb{P}^{t}$ is the transpose of $\mathbb{P}$, and $\mathrm{diag}(v)$ is the diagonal matrix whose diagonal entries are the components of the vector $v$. The vectors $d = (d_i)_i$ and $\gamma = (\gamma_i)_i$ collect the death and recovery rates. The disease persists in patch $i$ when $\liminf_{t\to\infty} I_i(t) > 0$.

**Patch reproduction numbers.** Let $\mathcal{R}_0^i = \beta_i/(d_i + \gamma_i)$ be the reproduction number of the isolated patch $i$ and

$$
\mathcal{R}_0^i(\mathbb{P}) = \mathcal{R}_0^i\sum_{j=1}^n\frac{\beta_j}{\beta_i}\,p_{ij}\,\frac{p_{ij}\,b_i/d_i}{\sum_{k=1}^np_{kj}\,b_k/d_k}.
$$

**Theorem.** Assume (HP1)–(HP2), allowing zero entries in $\mathbb{P}$.
1. If $\mathcal{R}_0^i(\mathbb{P}) > 1$, the disease persists in patch $i$.
2. If patch $i$ residents never share a patch with anyone else ($p_{kj} = 0$ for all $k \neq i$ whenever $p_{ij} > 0$), then $\mathcal{R}_0^i(\mathbb{P}) = \mathcal{R}_0^i\sum_j(\beta_j/\beta_i)p_{ij}$, and if this is below $1$, $I_i(t) \to 0$.

## Depends on

None.

## Proof depends on

None.

## Expansion

The patch-level persistence bound comes from the diagonal term of the $I_i$ equation. Under the isolation condition the cross terms vanish and the $I_i$ equation becomes a scalar logistic SIS equation with transmission $\sum_j\beta_jp_{ij}$.

So movement can create endemicity in an otherwise safe patch, by spending time in high-risk patches ($\beta_j/\beta_i > 1/\mathcal{R}_0^i$). It can also remove endemicity from a patch with $\mathcal{R}_0^i > 1$ when its residents spend enough time in low-risk patches.

## Sources

- Derdei Bichara, Yun Kang, Carlos Castillo-Chavez, Richard Horan and Charles Perrings, "SIS and SIR epidemic models under virtual dispersal", arXiv:1503.08881 (2015), Theorem 2.2 (Section 2), <https://doi.org/10.48550/arXiv.1503.08881>. Published version: Bulletin of Mathematical Biology 77(11) (2015), 2004–2034, <https://doi.org/10.1007/s11538-015-0113-5>; the locator above refers to the arXiv version.
