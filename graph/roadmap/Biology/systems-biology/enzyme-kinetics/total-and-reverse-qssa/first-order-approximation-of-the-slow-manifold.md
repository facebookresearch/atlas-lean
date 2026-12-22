# First-order approximation of the slow manifold

**Setting.** Let $S \subseteq \mathbb{R}^n$ be open and let $h(z, \varepsilon) = h^{(0)}(z) + \varepsilon h^{(1)}(z) + O(\varepsilon^2)$ be smooth on a neighbourhood of $S \times [0, \varepsilon_0]$, for the system $\dot z = h(z, \varepsilon)$, as on the [parameterized Tikhonov–Fenichel reduction formula](../../parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/tikhonov-fenichel-reduction-on-parameterized-critical-sets/parameterized-tikhonov-fenichel-reduction-formula.md) page. Assume:

1. there are a point $z_0$ in the zero set of $h^{(0)}$ and an integer $r$ with $1 \le r < n$ and $\operatorname{rank} Dh^{(0)}(z) = r$ for all $z$ in a neighbourhood $U$ of $z_0$, so that $Z = U \cap \{h^{(0)} = 0\}$ is an $(n - r)$-dimensional submanifold, the critical manifold;
2. $\mathbb{R}^n = \ker Dh^{(0)}(z) \oplus \operatorname{im} Dh^{(0)}(z)$ for every $z \in Z$;
3. there is $\nu > 0$ such that every nonzero eigenvalue of $Dh^{(0)}(z)$, $z \in U$, has real part at most $-\nu$.

Then on a neighbourhood $\widetilde U \subseteq U$ of $z_0$ there are smooth maps $P \colon \widetilde U \to \mathbb{R}^{n \times r}$ and $\mu \colon \widetilde U \to \mathbb{R}^r$ with $\operatorname{rank} P(z_0) = \operatorname{rank} D\mu(z_0) = r$, $h^{(0)} = P \mu$ on $\widetilde U$ and $Z \cap \widetilde U = \{\mu = 0\}$, and the $r \times r$ matrix $D\mu(z) P(z)$ is invertible on $\widetilde U$.

For small $\varepsilon > 0$ the system has an invariant slow manifold, of which $Z$ is the zeroth-order approximation.

**Theorem.** Put $\Psi_0 = (D\mu\, P)^{-1} D\mu\, h^{(1)}$ on $\widetilde U$. Up to first order in $\varepsilon$, the slow manifold of the system is given near $z_0$ by the equation

$$\mu(z) + \varepsilon \bigl(\Psi_0(z) + A(z)\, \mu(z)\bigr) = 0,$$

where $A$ is any smooth $r \times r$ matrix-valued function on $\widetilde U$: the function $\Phi = \mu + \varepsilon (\Psi_0 + A \mu)$ satisfies the invariance condition

$$D\Phi(z)\, h(z, \varepsilon) = \bigl(\Lambda_0(z) + \varepsilon \Lambda_1(z)\bigr)\, \Phi(z) + O(\varepsilon^2)$$

with smooth matrix-valued functions $\Lambda_0 = D\mu\, P$ and $\Lambda_1$. A smooth $\Psi$ makes $\mu + \varepsilon \Psi$ satisfy this condition with $\Lambda_0 = D\mu\, P$ exactly when $\Psi = \Psi_0 + A \mu$ for such an $A$, and two choices of $A$ give equations that agree up to terms of order $\varepsilon^2$. The choice $A = 0$ gives $\mu + \varepsilon \Psi_0 = 0$.

## Depends on

- [Parameterized Tikhonov–Fenichel reduction formula](../../parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/tikhonov-fenichel-reduction-on-parameterized-critical-sets/parameterized-tikhonov-fenichel-reduction-formula.md)

## Proof depends on

- [Parameterized Tikhonov–Fenichel reduction formula](../../parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/tikhonov-fenichel-reduction-on-parameterized-critical-sets/parameterized-tikhonov-fenichel-reduction-formula.md)

## Remarks

Other pages state these related results. [Fenichel's first theorem](persistence-of-normally-hyperbolic-critical-manifolds.md) gives, for a system with separated slow and fast variables, a locally invariant slow manifold near a compact normally hyperbolic critical manifold, and the [slow manifold of the Michaelis–Menten system](slow-manifold-of-the-michaelis-menten-system-at-low-enzyme-concentration.md) page applies it to Michaelis–Menten kinetics.

## Sources

- C. Lax and S. Walcher, "Singular perturbations and scaling", *Discrete and Continuous Dynamical Systems, Series B* 25(1) (2020), 1–29 (not read; unverified), <https://doi.org/10.3934/dcdsb.2019170>; arXiv:1807.03107v2 (4 October 2018), Appendix A: conditions (i)–(iii) and Proposition 9(a) (p. 28) and the paragraph after Proposition 9 (p. 29) for the setting, Proposition 10 and its proof (pp. 29–30) for the statement, <https://arxiv.org/abs/1807.03107v2>.
- A. Goeke and S. Walcher, "A constructive approach to quasi-steady state reductions", *Journal of Mathematical Chemistry* 52(10) (2014), 2596–2626, Theorem 1 and Remark 2 (not read; unverified), for the decomposition $h^{(0)} = P\mu$ of the setting, which Lax and Walcher restate in Appendix A, Proposition 9. <https://doi.org/10.1007/s10910-014-0402-5>
