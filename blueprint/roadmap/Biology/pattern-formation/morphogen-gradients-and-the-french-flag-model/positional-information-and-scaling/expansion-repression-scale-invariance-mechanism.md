# Expansion–repression feedback and scale-invariant patterning

In the Ben-Zvi–Barkai expansion–repression model on an embryo of length $L > 0$ with fixed proximal amplitude $M(0) = M_0$, coupling morphogen decay inversely to a rapidly diffusing morphogen-repressed expander pins $M(L) = T_{\mathrm{rep}}$ and forces $\lambda(L) \propto L$, making every French-flag relative boundary $x_\theta / L$ size-invariant.

**Setting.** Consider a morphogen profile $M(x)$ on $[0, L]$ ($L > 0$) with fixed proximal amplitude $M(0) = M_0 > 0$, zero distal flux $M'(L) = 0$, diffusivity $D_M > 0$, and spatially uniform decay length $\lambda(E) = \sqrt{D_M / \alpha(E)} > 0$ controlled by a fast-diffusing spatially homogeneous expander concentration $E > 0$ (so $\alpha(E)$ is strictly decreasing in $E$ with range $(0, \infty)$). In the sharp-repression steady-state limit, expander balance pins the distal morphogen concentration at a fixed repression threshold $T_{\mathrm{rep}} \in (0, M_0)$: $M(L) = T_{\mathrm{rep}}$.

**Theorem (Exact scale invariance of relative threshold positions).** Under either the exact finite-interval Neumann steady state $M(x) = M_0 \frac{\cosh((L-x)/\lambda)}{\cosh(L/\lambda)}$ or the far-field exponential approximation $M(x) = M_0 e^{-x / \lambda}$ (which ignores the distal reflection $M'(L) = 0$):

1. **Linear decay-length scaling:** The distal pinning equation $M(L) = T_{\mathrm{rep}}$ determines a unique decay length $\lambda(L) = L / \kappa$, where $\kappa = \ln(M_0 / T_{\mathrm{rep}}) > 0$ for the exponential form and $\kappa = \operatorname{arccosh}(M_0 / T_{\mathrm{rep}}) > 0$ for the exact finite-interval $\cosh$ profile.
2. **Exact proportional patterning:** For every intermediate fate threshold $\theta \in (T_{\mathrm{rep}}, M_0)$, the unique position $x_\theta \in (0, L)$ satisfying $M(x_\theta) = \theta$ obeys

$$\frac{x_\theta}{L} = \frac{\ln(M_0 / \theta)}{\ln(M_0 / T_{\mathrm{rep}})}$$

in the exponential approximation, and

$$\frac{x_\theta}{L} = 1 - \frac{1}{\kappa}\, \operatorname{arccosh}\!\left(\frac{\theta \cosh \kappa}{M_0}\right)$$

for the exact Neumann profile, both completely independent of embryo length $L > 0$.

## Depends on

- [Steady-state exponential morphogen profile](../profile.md)
- [French-flag boundary position for a threshold](../threshold-position.md)

## Proof depends on

- [Steady-state exponential morphogen profile](../profile.md)
- [French-flag boundary position for a threshold](../threshold-position.md)

## Sources

- D. Ben-Zvi and N. Barkai, "Scaling of morphogen gradients by an expansion-repression integral feedback control", *Proceedings of the National Academy of Sciences* 107(15) (2010), 6924–6929, Sec. "Results" and SI Appendix. <https://doi.org/10.1073/pnas.0912734107>
