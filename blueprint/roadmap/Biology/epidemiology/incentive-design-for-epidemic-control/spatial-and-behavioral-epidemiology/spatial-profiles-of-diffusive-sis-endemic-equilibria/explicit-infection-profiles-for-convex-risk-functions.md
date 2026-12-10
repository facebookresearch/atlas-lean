# Explicit infection profiles of the SIS model with recruitment for convex risk functions

Use the setting and notation of the [free-boundary limit of the diffusive SIS model with recruitment and disease death](free-boundary-limit-of-the-sis-model-with-recruitment-and-death.md): risk function $h = (\gamma + \eta)/\beta$, constant recruitment $\Lambda > h$ on $[0, L]$, limits $\hat S$ and $\mu$ of the endemic equilibria as $d_I \to 0$. Assume $h \in C^2([0, L])$.

**Theorem.**

1. *(Whole-habitat infection.)* If $-d_S h_{xx} \le \Lambda - h$ in $(0, L)$, $h_x(0) \ge 0$ and $h_x(L) \le 0$, then $\hat S = h$ on $[0, L]$ and

$$\frac{d\mu}{dx}(x) = \frac{\Lambda - h(x) + d_S h_{xx}(x)}{\eta(x)} \quad \text{for a.e. } x \in (0, L),$$

that is, $\mu$ restricted to $(0, L)$ is absolutely continuous with this density: $\mu(B) = \int_B (\Lambda - h + d_S h_{xx})/\eta \, dx$ for every Borel set $B \subset (0, L)$.

2. *(Neighbourhood of an interior minimum.)* If $h_x$ is non-decreasing on $[0, L]$ and $\Theta_h = \{\tau_0\}$ with $0 < \tau_0 < L$, then there are unique $0 < \tau_1 < \tau_0 < \tau_2 < L$ determined by

$$\tanh\Big(\frac{\tau_1}{\sqrt{d_S}}\Big) = -\frac{\sqrt{d_S}\, h_x(\tau_1)}{\Lambda - h(\tau_1)}, \qquad \tanh\Big(\frac{\tau_2 - L}{\sqrt{d_S}}\Big) = -\frac{\sqrt{d_S}\, h_x(\tau_2)}{\Lambda - h(\tau_2)},$$

such that $\hat S = h$ on $[\tau_1, \tau_2]$ and, on $(\tau_1, \tau_2)$, $\mu$ is absolutely continuous with the density $d\mu/dx$ of part 1; on $[0, \tau_1) \cup (\tau_2, L]$, $\hat S < h$ solves $-d_S \hat S_{xx} = \Lambda - \hat S$ with $\hat S_x(0) = \hat S_x(L) = 0$ and $\hat S(\tau_k) = h(\tau_k)$, and $\mu = 0$ there.
3. *(Boundary concentration.)* If $h_x$ is non-decreasing, $\Theta_h = \{L\}$ and $\tanh(L/\sqrt{d_S}) \le -\sqrt{d_S}\, h_x(L)/(\Lambda - h(L))$, then $\hat S$ is the unique positive solution of $-d_S \hat S_{xx} = \Lambda - \hat S$ on $(0, L)$, $\hat S_x(0) = 0$, $\hat S(L) = h(L)$, and the infection is a point mass at the boundary:

$$\mu([0, L)) = 0, \qquad \mu(\{L\}) = \frac{\Lambda L - \int_0^L \hat S\,dx}{\eta(L)} > 0.$$

4. If $h_x$ is non-decreasing, $\Theta_h = \{L\}$ and $-\sqrt{d_S}\, h_x(L)/(\Lambda - h(L)) < \tanh(L/\sqrt{d_S})$, then the left equation of part 2 has a unique root $\tau_1 \in (0, L)$; $\hat S = h$ on $[\tau_1, L]$, and on $(\tau_1, L)$ $\mu$ is absolutely continuous with the density $d\mu/dx$ of part 1; on $[0, \tau_1)$, $\hat S < h$ solves $-d_S \hat S_{xx} = \Lambda - \hat S$ with $\hat S_x(0) = 0$ and $\hat S(\tau_1) = h(\tau_1)$, and $\mu = 0$ there.
5. If $h_x$ is non-decreasing, $\Theta_h = \{0\}$ and $\tanh(L/\sqrt{d_S}) \le \sqrt{d_S}\, h_x(0)/(\Lambda - h(0))$, then $\hat S$ is the unique positive solution of $-d_S \hat S_{xx} = \Lambda - \hat S$ on $(0, L)$, $\hat S(0) = h(0)$, $\hat S_x(L) = 0$, and $\mu((0, L]) = 0$, $\mu(\{0\}) = (\Lambda L - \int_0^L \hat S\,dx)/\eta(0) > 0$.
6. If $h_x$ is non-decreasing, $\Theta_h = \{0\}$ and $\sqrt{d_S}\, h_x(0)/(\Lambda - h(0)) < \tanh(L/\sqrt{d_S})$, then the right equation of part 2 has a unique root $\tau_2 \in (0, L)$; $\hat S = h$ on $[0, \tau_2]$, and on $(0, \tau_2)$ $\mu$ is absolutely continuous with the density $d\mu/dx$ of part 1; on $(\tau_2, L]$, $\hat S < h$ solves $-d_S \hat S_{xx} = \Lambda - \hat S$ with $\hat S_x(L) = 0$ and $\hat S(\tau_2) = h(\tau_2)$, and $\mu = 0$ there.
7. If $\Theta_h = [\varrho_1, \varrho_2]$ with $0 < \varrho_1 < \varrho_2 < L$ and $h_x$ is non-decreasing on $[0, \varrho_1]$ and on $[\varrho_2, L]$, then the two equations of part 2 have unique roots $\tau_1 \in (0, \varrho_1)$ and $\tau_2 \in (\varrho_2, L)$, and the conclusions of part 2 hold on $[\tau_1, \tau_2]$.

## Remarks

The source's claims beyond the statement above. "In sharp contrast, for model (1.6), our result suggests that the disease will occupy a neighborhood of the interior highest-risk locations or even occupy the whole habitat $[0, L]$, or concentrates only at the boundary highest-risk location, depending on the risk function $h$." (Peng, Wang, Zhang and Zhou, *J. Math. Biol.* 87, 81 (2023), p. 11, the paragraph after Theorem 2.3; the contrast is with the conserved model of [infection concentrates at the highest-risk points of the diffusive SIS model with conserved population](infection-concentrates-at-highest-risk-points-in-the-conserved-sis-model.md).)

## Sources

- R. Peng, Z.-A. Wang, G. Zhang and M. Zhou, Novel spatial profiles of some diffusive SIS epidemic models, *J. Math. Biol.* 87, 81 (2023), <https://doi.org/10.1007/s00285-023-02013-4>; preprint arXiv:2301.01012v1, under the title "Novel Spatial Profiles of Population Distribution of Two Diffusive SIS Epidemic Models with Mass Action Infection Mechanism and Small Movement Rate for the Infected Individuals". Journal version: Theorem 2.3 (i)-(iii), equations (2.9)-(2.21) (equations (2.15)-(2.27) in the arXiv preprint). The source writes $\mu(\{x\})$ for the density on the open interval; the weak formulation of Theorem 2.2 identifies it as $d\mu/dx$. The source does not prove that the boundary masses are positive.
