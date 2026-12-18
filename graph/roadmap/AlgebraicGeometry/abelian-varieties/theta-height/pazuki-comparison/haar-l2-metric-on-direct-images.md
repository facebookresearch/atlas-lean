# The normalized-Haar $L^2$ metric on a direct image

Let $K$ be a number field with ring of integers $\mathcal O_K$, and let $\pi\colon\mathcal A\to\operatorname{Spec}\mathcal O_K$ be a semi-stable group scheme whose generic fiber is an abelian variety. Let $\overline{\mathcal L}$ be a cubist hermitian line bundle, as in a [Moret–Bailly model](../moret-bailly-models/moret-bailly-model.md), whose underlying line bundle $\mathcal L$ is ample on the generic fiber.

For each embedding $\sigma\colon K\hookrightarrow\mathbb C$, let $T=\mathcal A_\sigma(\mathbb C)$ be the resulting complex torus, let $\mu$ be its unique translation-invariant Borel probability measure, and let $\overline{\mathcal L}_\sigma$ be the base-changed hermitian holomorphic line bundle on $T$, with underlying bundle $\mathcal L_\sigma$. The complex fiber $(\pi_*\mathcal L)\otimes_{\mathcal O_K,\sigma}\mathbb C$ identifies canonically with $H^0(T,\mathcal L_\sigma)$, the space of global holomorphic sections. For sections $s_1,s_2,s$ in this space, the $L^2$ inner product and its induced squared norm are

$$
\begin{aligned}
\langle s_1,s_2\rangle_{L^2,\sigma}
  &=\int_T \langle s_1(q),s_2(q)\rangle_{\overline{\mathcal L}_\sigma,q}\,d\mu(q),\\
\lVert s\rVert_{L^2,\sigma}^2
  &=\int_T \lVert s(q)\rVert_{\overline{\mathcal L}_\sigma,q}^2\,d\mu(q).
\end{aligned}
$$

Here the pairing in the integrand is the given hermitian pairing on the fiber over $q$, taken linear in its first argument, and the pointwise norm is the one it induces. These inner products equip the locally free $\mathcal O_K$-module $\pi_*\mathcal L$ with the structure of a hermitian vector bundle $\pi_*\overline{\mathcal L}$ over $\operatorname{Spec}\mathcal O_K$.

## Depends on

- [Moret-Bailly models and MB number fields](../moret-bailly-models/moret-bailly-model.md)

## Proof depends on

None.

## Sources

- F. Pazuki, "Theta height and Faltings height", Bull. Soc. Math. France 140 (2012), 19–49, doi:10.24033/bsmf.2623; arXiv:0907.1458v2, §3.1, p. 11, immediately before Definition 3.1.
