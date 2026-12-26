# Bartlett–Foster–Telgarsky spectrally normalized margin bound

For depth-$L$ feedforward networks with Lipschitz activations, covering-number Rademacher analysis yields a width-independent margin generalization bound controlled by the spectral complexity $(\prod_i \rho_i s_i)(\sum_i (b_i/s_i)^{2/3})^{3/2}$.

Let $L \ge 1$ be the depth of a feedforward neural network $F_{\mathcal{A}} : \mathbb{R}^d \to \mathbb{R}^k$ defined by $x \mapsto \sigma_L(A_L \cdots \sigma_1(A_1 x)\cdots)$, where each activation $\sigma_i$ is $\rho_i$-Lipschitz with $\sigma_i(0) = 0$ and each layer has a fixed reference matrix $M_i$ (for instance $0$ or the identity).

For any weight tuple $\mathcal{A} = (A_1, \dots, A_L)$ with nonzero spectral norms $s_i = \|A_i\|_\sigma > 0$ and $b_i = \|A_i^\top - M_i^\top\|_{2,1}$, define its **spectral complexity**

$$
R_{\mathcal{A}} = \left( \prod_{i=1}^{L} \rho_i s_i \right) \left( \sum_{i=1}^{L} \left( \frac{b_i}{s_i} \right)^{2/3} \right)^{3/2}.
$$

For an i.i.d. sample $S = \{(x_j, y_j)\}_{j=1}^n$ with data matrix $X \in \mathbb{R}^{n \times d}$, maximum layer width $W$, and confidence $\delta \in (0, 1)$, with probability at least $1 - \delta$ simultaneously for every margin $\gamma > 0$ and every network $F_{\mathcal{A}}$ (Bartlett, Foster, and Telgarsky, Theorem 1.1):

$$
\Pr_{(x,y)}\bigl[\arg\max_j F_{\mathcal{A}}(x)_j \ne y\bigr] \le \hat{\mathcal{R}}_{\gamma}(F_{\mathcal{A}}) + \tilde{O}\!\left( \frac{\|X\|_F \, R_{\mathcal{A}}}{\gamma n} \ln W + \sqrt{\frac{\ln(1/\delta)}{n}} \right),
$$

where $\hat{\mathcal{R}}_\gamma$ is the empirical $\gamma$-ramp margin loss. The bound depends on layer width $W$ only logarithmically.

## Depends on

- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)
- [Fixed-margin Rademacher generalization bound](../../rademacher-and-margin-bounds/fixed-margin-rademacher-bound.md)

## Proof depends on

- [Expected risk](../../risk.md)
- [Empirical risk](../../empirical-risk.md)
- [Fixed-margin Rademacher generalization bound](../../rademacher-and-margin-bounds/fixed-margin-rademacher-bound.md)

## Expansion

A complete expansion formalizes the inductive covering-number proof of Bartlett, Foster, and Telgarsky (2017):

1. **Maurey empirical log-covering bound for matrix products (Lemma 3.2).** Bound the log $\ell_2$ covering number $\ln \mathcal{N}(\mathcal{F}_b, \varepsilon, \|\cdot\|_2)$ (for $\|A^\top\|_{2,1} \le b$) by $O(b^2 \|X\|_F^2 \varepsilon^{-2} \ln(2 W^2))$ via Maurey's sparsification lemma.
2. **Layer-by-layer covering induction.** Propagate per-layer covering scales $\varepsilon_1, \dots, \varepsilon_L$ through $\rho_i s_i$-Lipschitz layers and optimize the scale allocation via Hölder's inequality to obtain the $(2/3, 3/2)$ spectral complexity $R_{\mathcal{A}}$.
3. **Dudley entropy integral and union bound over norms and margins.** Integrate the log covering number via Dudley's chaining bound and apply a union bound over dyadic grids of $(s_i, b_i, \gamma)$.

- Prove that for conjugate exponents $(p, q)$ and $(r, s)$ with $p \le 2$, reals $a, b, \varepsilon > 0$, a positive integer $m$ and a matrix $X \in \mathbb R^{n \times d}$ with $\|X\|_p \le b$, where $\|X\|_p$ is the entrywise $p$-norm, $\|A\|_{q,s} = \bigl\|(\|A_{:,1}\|_q, \dots, \|A_{:,m}\|_q)\bigr\|_s$ is the $s$-norm of the vector of $q$-norms of the columns of $A$, $\|\cdot\|_2$ is the entrywise (Frobenius) norm, and $\mathcal N(U, \varepsilon, \|\cdot\|_2)$ is the least cardinality of a subset $V \subseteq U$ with $\sup_{A \in U} \min_{B \in V} \|A - B\|_2 \le \varepsilon$, $\ln \mathcal N\bigl(\{XA : A \in \mathbb R^{d \times m}, \|A\|_{q,s} \le a\}, \varepsilon, \|\cdot\|_2\bigr) \le \bigl\lceil a^2 b^2 m^{2/r}/\varepsilon^2 \bigr\rceil \ln(2dm)$ (stated without proof in Bartlett, Foster and Telgarsky, 2017, arXiv:1706.08498v2, Lemma 3.2, p. 7).
- Prove that for a class $\mathcal F$ of real functions with values in $[0, 1]$ that contains the zero function, and a sample $S = (x_1, \dots, x_n)$, writing $\mathcal F_{|S} = \{(f(x_1), \dots, f(x_n)) : f \in \mathcal F\} \subseteq \mathbb R^n$, $\mathfrak R(\mathcal F_{|S}) = \mathbb E_\epsilon \sup_{f \in \mathcal F} \frac1n \sum_{t=1}^n \epsilon_t f(x_t)$ with $\epsilon_1, \dots, \epsilon_n$ independent and uniform on $\{-1, +1\}$, and $\mathcal N(\mathcal F_{|S}, \varepsilon, \|\cdot\|_2)$ for the least cardinality of a subset of $\mathcal F_{|S}$ that covers it at scale $\varepsilon$ in the Euclidean norm of $\mathbb R^n$ (not divided by $\sqrt n$), $\mathfrak R(\mathcal F_{|S}) \le \inf_{\alpha > 0}\Bigl(\frac{4\alpha}{\sqrt n} + \frac{12}{n}\int_\alpha^{\sqrt n} \sqrt{\ln \mathcal N(\mathcal F_{|S}, \varepsilon, \|\cdot\|_2)}\,d\varepsilon\Bigr)$ (Bartlett, Foster and Telgarsky, 2017, arXiv:1706.08498v2, Lemma A.5, p. 14).
- Prove that for vector spaces $V_1, \dots, V_{L+1}$ with norms $|\cdot|_i$ and $W_2, \dots, W_{L+1}$ with norms $|||\cdot|||_i$, scales $\varepsilon_1, \dots, \varepsilon_L > 0$, maps $\sigma_i : W_{i+1} \to V_{i+1}$ with $|\sigma_i(z) - \sigma_i(z')|_{i+1} \le \rho_i\, |||z - z'|||_{i+1}$, classes $\mathcal B_i$ of linear maps $A_i : V_i \to W_{i+1}$ with $\sup_{|Z|_i \le 1} |||A_i Z|||_{i+1} \le c_i$, and $Z \in V_1$ with $|Z|_1 \le B$, writing $F_{(A_1, \dots, A_i)}(Z) = \sigma_i(A_i \sigma_{i-1}(\cdots \sigma_1(A_1 Z) \cdots))$, $F_\emptyset(Z) = Z$, and $\mathcal N(U, \varepsilon, \|\cdot\|)$ for the least cardinality of a subset of $U$ that covers $U$ at scale $\varepsilon$ in $\|\cdot\|$, the set $H_Z = \{F_{(A_1, \dots, A_L)}(Z) : A_i \in \mathcal B_i\}$ satisfies $\mathcal N(H_Z, \tau, |\cdot|_{L+1}) \le \prod_{i=1}^L \sup_{A_j \in \mathcal B_j,\, j < i} \mathcal N\bigl(\{A_i F_{(A_1, \dots, A_{i-1})}(Z) : A_i \in \mathcal B_i\}, \varepsilon_i, |||\cdot|||_{i+1}\bigr)$ with $\tau = \sum_{j \le L} \varepsilon_j \rho_j \prod_{l=j+1}^L \rho_l c_l$ (Bartlett, Foster and Telgarsky, 2017, arXiv:1706.08498v2, Lemma A.7, p. 18).

## Sources

- P. L. Bartlett, D. J. Foster, and M. Telgarsky, *Spectrally-normalized margin bounds for neural networks*, Advances in Neural Information Processing Systems 30 (NeurIPS 2017), Theorem 1.1 and Lemma A.7. <https://proceedings.neurips.cc/paper/2017/hash/b22b257ad0519d4500539da3c8bcf4dd-Abstract.html>
- arXiv:1706.08498v2 (2017), read; published as P. L. Bartlett, D. J. Foster and M. Telgarsky, Advances in Neural Information Processing Systems 30 (NeurIPS 2017).
