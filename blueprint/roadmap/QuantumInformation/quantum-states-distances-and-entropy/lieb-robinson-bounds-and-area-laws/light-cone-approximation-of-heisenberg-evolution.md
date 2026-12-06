# Light-cone approximation of Heisenberg time evolution

For $A \in \mathcal{A}_x$ in a spin system with Lieb–Robinson velocity $v_{\mathrm{LR}}$ and decay $\mu > 0$, Haar-averaging $\tau_t(A)$ outside $B_\ell(x)$ yields a localized operator $\tilde{A}_\ell(t) \in \mathcal{A}_{B_\ell(x)}$ within $2\|A\||B_\ell(x)^c|e^{-\mu(\ell - v_{\mathrm{LR}}|t|)}$, and truncated evolution obeys an explicit boundary-sum bound.

Let $(\Lambda, \operatorname{dist})$ be a finite metric graph with local Hilbert-space dimension $d \ge 2$ and interaction $\Phi$ satisfying $\|\Phi\|_\mu < \infty$ ($\mu > 0$, Lieb–Robinson velocity $v_{\mathrm{LR}} = 2\|\Phi\|_\mu / \mu$). For a site $x \in \Lambda$ and radius $\ell > 0$, let $B_\ell(x) = \{y \in \Lambda : \operatorname{dist}(x, y) \le \ell\}$ be the closed ball of radius $\ell$ around $x$, and let $B_\ell(x)^c = \Lambda \setminus B_\ell(x)$.

**(1) Exact Haar-average localization onto $B_\ell(x)$.** (Bravyi–Hastings–Verstraete 2006, equation (6)) Define the localized operator $\tilde{A}_\ell(t) \in \mathcal{A}_{B_\ell(x)}$ by averaging $\tau_t(A)$ over the Haar measure $\mu_H$ on the unitary group $U(\mathcal{H}_{B_\ell(x)^c})$ acting on the complement of $B_\ell(x)$:

$$
\tilde{A}_\ell(t) = \int_{U(\mathcal{H}_{B_\ell(x)^c})} U\, \tau_t(A)\, U^\dagger\, d\mu_H(U) \in \mathcal{A}_{B_\ell(x)}.
$$

Then for every $A \in \mathcal{A}_x$ and $t \in \mathbb{R}$,

$$
\bigl\|\tau_t(A) - \tilde{A}_\ell(t)\bigr\| \le \sup_{U \in U(\mathcal{H}_{B_\ell(x)^c})} \bigl\|\bigl[\tau_t(A),\, U\bigr]\bigr\| \le 2\,\|A\|\,\bigl|B_\ell(x)^c\bigr|\, e^{-\mu(\ell - v_{\mathrm{LR}} |t|)}.
$$

**(2) Truncated-Hamiltonian light-cone evolution.** Let $H_{B_\ell(x)} = \sum_{Z \subseteq B_\ell(x)} \Phi(Z)$ generate the restricted evolution $\tau_t^{(\ell)}(A) = e^{it H_{B_\ell(x)}} A e^{-it H_{B_\ell(x)}} \in \mathcal{A}_{B_\ell(x)}$, and let $\partial B_\ell(x) = \{Z \subseteq \Lambda : Z \cap B_\ell(x) \neq \emptyset \text{ and } Z \cap B_\ell(x)^c \neq \emptyset\}$ be the boundary interactions. By Duhamel's formula and the Lieb–Robinson bound,

$$
\bigl\|\tau_t(A) - \tau_t^{(\ell)}(A)\bigr\| \le 2\,\|A\|\, \left(\sum_{Z \in \partial B_\ell(x)} |Z|\,\|\Phi(Z)\|\, e^{-\mu \operatorname{dist}(x, Z)}\right) \frac{e^{\mu v_{\mathrm{LR}} |t|} - 1}{\mu v_{\mathrm{LR}}},
$$

which decays exponentially in $\ell - v_{\mathrm{LR}} |t|$ for every finite-range or exponentially decaying lattice interaction (uniformly in $|\Lambda|$).

## Proof sketch

For (1), because $\tilde{A}_\ell(t)$ commutes with every unitary on $\mathcal{H}_{B_\ell(x)^c}$, Schur's lemma implies $\tilde{A}_\ell(t) \in \mathcal{A}_{B_\ell(x)}$; moreover, $\tau_t(A) - \tilde{A}_\ell(t) = \int [\tau_t(A), U] U^\dagger\, d\mu_H(U)$, so the triangle inequality and the Lieb–Robinson bound on $Y = B_\ell(x)^c$ give the exact inequality. For (2), differentiating $g(s) = \tau_{t - s}\bigl(\tau_s^{(\ell)}(A)\bigr)$ gives $\tau_t(A) - \tau_t^{(\ell)}(A) = -i \int_0^t \tau_{t-s}\bigl([H_\Lambda - H_{B_\ell(x)},\, \tau_s^{(\ell)}(A)]\bigr)\,ds$; only boundary terms $Z \in \partial B_\ell(x)$ fail to commute with $\mathcal{A}_{B_\ell(x)}$, and applying the Lieb–Robinson bound inside $B_\ell(x)$ to each $\|[\tau_s^{(\ell)}(A), \Phi(Z)]\|$ and integrating over $s \in [0, |t|]$ yields the boundary-sum estimate.

## Depends on

- [Lieb–Robinson velocity bound for quantum spin systems](lieb-robinson-velocity-bound.md)

## Proof depends on

- [Lieb–Robinson velocity bound for quantum spin systems](lieb-robinson-velocity-bound.md)

## Sources

- S. Bravyi, M. B. Hastings and F. Verstraete, *Lieb–Robinson bounds and the generation of correlations and topological quantum order*, Phys. Rev. Lett. 97 (2006), 050401, equations (5)–(7). <https://doi.org/10.1103/PhysRevLett.97.050401>
- B. Nachtergaele and R. Sims, *Lieb–Robinson bounds and the exponential clustering theorem*, Commun. Math. Phys. 265 (2006), 119–130, Section 2. <https://doi.org/10.1007/s00220-006-1556-1>
