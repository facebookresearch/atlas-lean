# Spectrum-preserving transformations and reducibility of the effective reproduction number

**Setting.** Let $(\Omega,\mathcal F,\mu)$ be a measured space with $\mu$ a non-zero $\sigma$-finite measure and $p \in [1,\infty)$. For a positive compact operator $T$ on $L^p(\mu)$, $\mathrm{Spec}[T]$ is its spectrum and $R_e[T]$ its [effective reproduction number](convexity-and-concavity-of-the-effective-reproduction-number-for-compact-operators.md). For a measurable $h : \Omega \to [0,\infty)$, $M_h$ is multiplication by $h$, and $\mathbb 1_{\{h>0\}}$ is the indicator of $\{h>0\}$.

**Theorem.** Let $T$ be a positive compact operator on $L^p(\mu)$, $p \in [1,\infty)$, and $h$ a measurable non-negative function on $\Omega$.

1. If $M_hT$ and $TM_h$ are positive compact operators (on $L^r(\mu)$, resp. $L^s(\mu)$, for
   possibly distinct $r, s \in [1,\infty)$), then

    $$\mathrm{Spec}[M_hT] = \mathrm{Spec}[M_hTM_{\{h>0\}}] = \mathrm{Spec}[M_{\{h>0\}}TM_h] = \mathrm{Spec}[TM_h]$$

    and the same equalities hold with $R_e$ in place of $\mathrm{Spec}$.
2. If $h$ is positive and $M_hTM_{1/h}$ is a positive compact operator (on some $L^r(\mu)$, $r \in [1,\infty)$ possibly distinct from $p$), then $\mathrm{Spec}[T] = \mathrm{Spec}[M_hTM_{1/h}]$ and $R_e[T] = R_e[M_hTM_{1/h}]$.
3. The adjoint operator $T^\top$ is a positive compact operator on $L^q(\mu)$, $q = p/(p-1)$, and $\mathrm{Spec}[T] = \mathrm{Spec}[T^\top]$ and $R_e[T] = R_e[T^\top]$.

Hence models that differ by such transformations (for instance, kernels written with susceptibility on the left or infectiousness on the right) have the same $R_e$ function and the same optimal vaccination strategies.

## Remarks

The source's claims beyond the statement above. "Let $T$ be a positive compact operator on $L^p$ for some $p \in [1,+\infty)$. We have: $\mathrm{Spec}[T] = \mathrm{Spec}[T'] = \bigcup_{i\in I}\mathrm{Spec}[T_i]$ and $R_e[T] = R_e[T'] = \max_{i\in I} R_e[T_i]$" (arXiv:2211.11862, Corollary 5.4), where $T' = \sum_{i\in I} T_i$ is a decomposition of (a positive compact operator equivalent to) $T$ into irreducible atoms $T_i$; not stated here, since it needs Section 5's quasi-irreducible and monatomic operator decomposition, which this page does not otherwise use.

## Sources

- Jean-François Delmas, Dylan Dronnier and Pierre-André Zitt, "The effective reproduction number: convexity, concavity and invariance", arXiv:2211.11862 (2022), Lemma 3.1, Corollary 5.4, <https://doi.org/10.48550/arXiv.2211.11862>. Published version: Journal of the European Mathematical Society 27 (2024) 3249–3274, <https://doi.org/10.4171/jems/1431>.
