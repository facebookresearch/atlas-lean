# Pseudorandomness of Ring-LWE for any ring and modulus

Peikert, Regev and Stephens-Davidowitz proved that decision Ring-LWE is hard, under a quantum worst-case assumption on ideal lattices, for every number field and every modulus, removing earlier restrictions to cyclotomic rings and special moduli.

**Theorem (Peikert–Regev–Stephens-Davidowitz, 2017).** Let $K$ be a number field of degree $n = s_1 + 2 s_2$ with $s_1$ real embeddings and $s_2$ pairs of complex embeddings, $R = \mathcal{O}_K$ its ring of integers, $R^\vee$ the codifferent ideal, $K_{\mathbb{R}} = K \otimes_{\mathbb{Q}} \mathbb{R}$ identified with the space $H \subseteq \mathbb{R}^{s_1} \times \mathbb{C}^{2 s_2}$ via the canonical embedding, and $\mathbb{T} = K_{\mathbb{R}}/R^\vee$. For an integer $q \ge 2$ and an ideal $I$ write $I_q = I/qI$. For $s \in R^\vee_q$ and a distribution $\psi$ on $K_{\mathbb{R}}$, the Ring-LWE distribution $A_{s,\psi}$ on $R_q \times \mathbb{T}$ outputs $(a, b = (a s)/q + e \bmod R^\vee)$ with $a$ uniform in $R_q$ and $e \sim \psi$. For a distribution $\Upsilon$ over error distributions, decision $R\text{-}\mathrm{LWE}_{q,\Upsilon}$ asks to distinguish, with non-negligible advantage, independent samples of $A_{s,\psi}$ for $(s, \psi)$ drawn from the uniform distribution on $R^\vee_q$ times $\Upsilon$, from the same number of independent uniform samples of $R_q \times \mathbb{T}$. Fix $f(n) = \omega(\sqrt{\log n})$ and $\alpha > 0$, and let $\Upsilon_\alpha$ output the elliptical Gaussian $D_r$ on $K_{\mathbb{R}}$ whose parameters are sampled as follows: for $i \le s_1$, $r_i^2 = \alpha^2 (x_i^2 + f(n)^2)/2$ with $x_i \sim D_1$, and for each complex pair $r_i^2 = r_{i + s_2}^2 = \alpha^2 (x_i^2 + y_i^2 + f(n)^2)/2$ with $x_i, y_i \sim D_{1/\sqrt 2}$. Let $\alpha \in (0,1)$ and let $q \ge 2$ be an integer with $\alpha q \ge 2 \cdot \omega(1)$. Then there is a polynomial-time quantum reduction from the discrete Gaussian sampling problem $K\text{-}\mathrm{DGS}_\gamma$ on fractional ideals $I$ of $K$ to decision $R\text{-}\mathrm{LWE}_{q,\Upsilon_\alpha}$, for every

$$
\gamma = \max\big\{ \eta(I) \cdot \sqrt 2/\alpha \cdot \omega(1),\ \sqrt{2n}/\lambda_1(I^\vee) \big\},
$$

where $\eta$ is the smoothing parameter and $\lambda_1(I^\vee)$ the minimum distance of the dual ideal. Consequently, for $\alpha q \ge \omega(1)$, there is a polynomial-time quantum reduction from $K\text{-}\mathrm{SIVP}_\gamma$ on ideal lattices to decision $R\text{-}\mathrm{LWE}_{q,\Upsilon_\alpha}$ for an approximation factor $\gamma \le \max\{\omega(\sqrt{n \log n}/\alpha), \sqrt{2n}\}$.

## Expansion

The reduction follows Regev's iterative quantum step, alternating between a classical step that uses a decision Ring-LWE oracle to solve a bounded-distance-decoding problem on the dual ideal lattice and a quantum step that turns such decoding into discrete Gaussian samples of slightly smaller width. The new ingredient is a direct reduction from decision Ring-LWE with an elliptical Gaussian error family to the bounded-distance-decoding oracle needed in each step, which avoids passing through search Ring-LWE and hence avoids the search-to-decision reduction that previously required cyclotomic fields and special moduli. Using an error family rather than a single fixed error distribution is what makes the oracle hybrid argument work for every field and modulus.

Key unstated prerequisites needed before this node is ready for formalization:

- Number fields, rings of integers, the codifferent $R^\vee$, and the canonical embedding with its Gaussian measures.
- Ideal lattices, the smoothing parameter, and discrete Gaussian sampling on lattices.
- Regev's quantum reduction framework and the reduction from decision Ring-LWE to bounded-distance decoding.

## Depends on

- [Hardness of Ring-LWE from worst-case problems on ideal lattices](ring-lwe-hardness.md)

## Proof depends on

- [Hardness of Ring-LWE from worst-case problems on ideal lattices](ring-lwe-hardness.md)
- [Regev's quantum worst-case to average-case reduction for LWE](regev-worst-case-reduction.md)

## Sources

- C. Peikert, O. Regev and N. Stephens-Davidowitz, "Pseudorandomness of ring-LWE for any ring and modulus", Proc. 49th ACM STOC (2017), 461–473, [https://doi.org/10.1145/3055399.3055489](https://doi.org/10.1145/3055399.3055489) (Definitions 2.14–2.15, Definition 6.1, Theorem 6.2 and Corollary 6.3, numbered as in the full version).
