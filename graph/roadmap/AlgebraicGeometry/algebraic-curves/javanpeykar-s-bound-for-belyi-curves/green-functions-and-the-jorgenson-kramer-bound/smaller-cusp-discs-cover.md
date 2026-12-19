# The smaller cusp discs cover a Belyi curve

**Lemma (Javanpeykar, proof of Theorem 3.4.5, p. 110).** Let $\pi\colon Y\to X(2)$ be a Belyi cover of degree $d$, with $Y$ of positive genus. For each cusp $y$ of $Y$, write $(V_y,w_y)$ for its lifted unit-disc chart. Set $s_1=\sqrt{1/2}$ and $r_1=s_1^{1/d}$. The discs $V_y^{r_1}=\{x\in V_y:|w_y(x)|<r_1\}$ cover $Y$.

For a base cusp $\kappa$, let $B_\kappa^{s_1}=\{u\in B_\kappa:|z_\kappa(u)|<s_1\}$, where $(B_\kappa,z_\kappa)$ is its unit-disc chart. The proof of Theorem 3.4.5 uses the fact that these three smaller base discs cover $X(2)$. If $x\in V_y$ and $\pi(x)\in B_\kappa^{s_1}$ for $\kappa=\pi(y)$, the coordinate identity and the bound $e_y\le d$ on the ramification index give

$$|w_y(x)|^{e_y}=|z_\kappa(\pi(x))|<s_1=r_1^d\le r_1^{e_y}.$$

Thus $x\in V_y^{r_1}$. The lifted charts above $\kappa$ cover $\pi^{-1}(B_\kappa)$, so pulling back the base covering proves the claim.

## Depends on

- [Belyi covers of the modular curve $X(2)$](../belyi-cover-of-x2.md)

## Sources

- A. Javanpeykar, *Polynomial bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), 89–140, <https://doi.org/10.2140/ant.2014.8.89>, §3.2, p. 106 (lifted charts); Definition 3.4.4 and proof of Theorem 3.4.5, p. 110.
