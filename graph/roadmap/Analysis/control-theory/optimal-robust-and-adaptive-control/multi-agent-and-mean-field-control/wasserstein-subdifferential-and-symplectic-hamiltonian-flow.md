# Localized Wasserstein subdifferentials and the Hamiltonian of mean-field control

Bonnet–Frankowska define localized sub- and superdifferentials of functionals on compactly supported measures through optimal transport plans, call a functional locally differentiable when they meet in one element of the tangent space, its Wasserstein gradient, and attach to a controlled non-local velocity a Hamiltonian on state–costate measures.

Let $d \ge 1$. $\mathcal{P}_2(\mathbb{R}^d)$ and $\mathcal{P}_c(\mathbb{R}^d)$ are the Borel probability measures with finite second moment and with compact support; $\Gamma(\mu, \nu)$ is the set of transport plans between $\mu$ and $\nu$ and $\Gamma_o(\mu, \nu)$ the set of plans optimal for $W_2$. For $\mu \in \mathcal{P}_c(\mathbb{R}^d)$ and $R > 0$, $B_\mu(R) = \bigcup_{x \in \operatorname{supp}(\mu)} B(x, R)$ (equation (3)). The **analytical tangent space** at $\mu \in \mathcal{P}_2(\mathbb{R}^d)$ is $\operatorname{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d) = \overline{\{\nabla \xi : \xi \in C_c^\infty(\mathbb{R}^d)\}}^{L^2(\mu)}$. A functional $\phi : \mathcal{P}_c(\mathbb{R}^d) \to \mathbb{R}$ means $\phi : \mathcal{P}_2(\mathbb{R}^d) \to \mathbb{R} \cup \{\pm\infty\}$ finite on $\mathcal{P}_c(\mathbb{R}^d)$.

**Definition 3.1 (localized sub- and superdifferential).** Let $\mu \in \mathcal{P}_c(\mathbb{R}^d)$. A map $\xi \in L^2(\mathbb{R}^d, \mathbb{R}^d; \mu)$ belongs to the **localized subdifferential** $\partial_{loc}^- \phi(\mu)$ if for every $R > 0$ and every $\nu \in \mathcal{P}(B_\mu(R))$,

$$
\phi(\nu) - \phi(\mu) \ge \inf_{\gamma \in \Gamma_o(\mu, \nu)} \int_{\mathbb{R}^{2d}} \langle \xi(x), y - x \rangle\, d\gamma(x, y) + o_R\bigl(W_2(\mu, \nu)\bigr). \tag{13}
$$

It belongs to the **strong localized subdifferential** $\partial_{S, loc}^- \phi(\mu)$ if for every $R > 0$, every $\nu \in \mathcal{P}(B_\mu(R))$ and each $\boldsymbol{\mu} \in \Gamma(\mu, \nu)$,

$$
\phi(\nu) - \phi(\mu) \ge \int_{\mathbb{R}^{2d}} \langle \xi(x), y - x \rangle\, d\boldsymbol{\mu}(x, y) + o_R\bigl(W_{2, \boldsymbol{\mu}}(\mu, \nu)\bigr), \qquad W_{2, \boldsymbol{\mu}}(\mu, \nu) = \Bigl(\int_{\mathbb{R}^{2d}} |x - y|^2\, d\boldsymbol{\mu}(x, y)\Bigr)^{1/2}. \tag{14}
$$

$\xi$ belongs to the **localized superdifferential** $\partial_{loc}^+ \phi(\mu)$ if $-\xi \in \partial_{loc}^-(-\phi)(\mu)$, and similarly for strong localized superdifferentials.

**Definition 3.3 (locally differentiable functional).** $\phi$ is **locally differentiable** at $\mu \in \mathcal{P}_c(\mathbb{R}^d)$ if there is $\nabla \phi(\mu) \in \operatorname{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$, the **Wasserstein gradient** of $\phi$ at $\mu$, with $\partial_{loc}^- \phi(\mu) \cap \partial_{loc}^+ \phi(\mu) = \{\nabla \phi(\mu)\}$; it is locally differentiable over $\mathcal{P}_c(\mathbb{R}^d)$ if this holds at every $\mu$. **Definition 3.8.** A map $\phi : \mathcal{P}_c(\mathbb{R}^d) \to \mathbb{R}^m$ is locally differentiable at $\mu$ if each component is; for $m = d$, $D_\mu \phi(\mu)(\cdot)$ is the matrix whose rows are the gradients $\nabla \phi_i(\mu)(\cdot)$ (Remark 3.9).

**Hamiltonian (Section 4, (71)).** For a compact metric space $(U, d_U)$ and a controlled non-local velocity field $v : [0, T] \times \mathcal{P}_c(\mathbb{R}^d) \times U \times \mathbb{R}^d \to \mathbb{R}^d$, the **Hamiltonian** $\mathbb{H} : [0, T] \times \mathcal{P}_c(\mathbb{R}^{2d}) \times U \to \mathbb{R}$ is

$$
\mathbb{H}(t, \nu, u) = \int_{\mathbb{R}^{2d}} \bigl\langle r,\, v(t, \pi_\#^1 \nu, u, x) \bigr\rangle\, d\nu(x, r),
$$

where $\pi^1(x, r) = x$, and $J_{2d} = \begin{pmatrix} 0 & \mathrm{Id} \\ -\mathrm{Id} & 0 \end{pmatrix}$ is the symplectic matrix of $\mathbb{R}^{2d}$.

## Remarks

The source's claims beyond the statement above. Bonnet–Frankowska (Section 3.1): "By a direct adaptation of the proofs of [37, Section 3] with finite radii $R > 0$, it can be shown that $\partial_{loc}^- \phi(\mu) \cap \partial_{loc}^+ \phi(\mu)$ contains at most one element, which also belongs to $\operatorname{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$." Proposition 3.5 (Section 3.1), for $\partial_{loc}^- \phi(\mu) \ne \emptyset$: "any localised subdifferential which belongs to the analytical tangent space $\operatorname{Tan}_\mu \mathcal{P}_2(\mathbb{R}^d)$ is also a strong localised subdifferential."

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md): the distance $W_2$ and its optimal plans.

## Proof depends on

None.

## Sources

- [B. Bonnet and H. Frankowska, Necessary optimality conditions for optimal control problems in Wasserstein spaces, *Appl. Math. Optim.* 84 (2021), 1281–1330](https://doi.org/10.1007/s00245-021-09772-w), Section 2.1, equation (3) and the tangent space; Section 3.1, Definitions 3.1, 3.3 and 3.8, Proposition 3.5 and Remark 3.9; Section 4, equation (71).
