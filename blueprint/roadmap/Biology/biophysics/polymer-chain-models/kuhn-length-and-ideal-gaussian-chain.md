# Kuhn length and ideal Gaussian chain

For an ideal polymer chain of contour length $L_c > 0$, the Kuhn length $b_K$ is the effective segment length of an equivalent freely jointed chain sharing the same contour length and long-chain mean-square end-to-end distance; the ideal Gaussian chain assigns a three-dimensional Gaussian density to the end-to-end vector $\mathbf{R} \in \mathbb{R}^3$.

**Definition.** Given an ideal polymer model with contour length $L_c > 0$ and mean-square end-to-end distance $\langle R^2 \rangle(L_c)$ satisfying $0 < \lim_{L_c \to \infty} \langle R^2 \rangle(L_c)/L_c < \infty$, the **Kuhn length** is

$$b_K = \lim_{L_c \to \infty} \frac{\langle R^2 \rangle(L_c)}{L_c} > 0,$$

and the corresponding **Kuhn step count** is $N_K = L_c / b_K$.

*Remark:* For the three-dimensional Kratky–Porod worm-like chain with persistence length $L_p > 0$, $\langle R^2 \rangle / L_c \to 2 L_p$, so $b_K = 2 L_p$.

For parameters $N \ge 1$, segment length $b > 0$, and temperature $T > 0$ ($k_B > 0$), the **ideal Gaussian chain** specifies the end-to-end probability density on $\mathbb{R}^3$,

$$P_N(\mathbf{R}) = \left(\frac{3}{2\pi N b^2}\right)^{3/2} \exp\!\left(-\frac{3 |\mathbf{R}|^2}{2 N b^2}\right),$$

its entropic Helmholtz free energy $F(\mathbf{R}) = F_{\mathrm{ref}} - k_B T \ln P_N(\mathbf{R})$ up to an $\mathbf{R}$-independent reference constant $F_{\mathrm{ref}}$,

$$F(\mathbf{R}) = F_0 + \frac{3 k_B T}{2 N b^2} |\mathbf{R}|^2, \qquad F_0 = F_{\mathrm{ref}} + \frac{3}{2} k_B T \ln\!\left(\frac{2\pi N b^2}{3}\right),$$

and its **entropic spring constant** $k_{\mathrm{ent}} = 3 k_B T / (N b^2) > 0$. The Gaussian density assigns nonzero mass to $|\mathbf{R}| > N b$ and approximates a discrete finite-extensibility chain only in the weak-extension regime $|\mathbf{R}| \ll N b$.

## Depends on

- [Mean-square end-to-end distance of the worm-like chain](worm-like-chain-mean-square-end-to-end-distance-kratky-porod.md)

## Proof depends on

None.

## Sources

- M. Rubinstein and R. H. Colby, *Polymer Physics*, Oxford University Press (2003), Ch. 2 (Ideal Chains: Kuhn length, Gaussian end-to-end distribution, and entropic spring free energy). <https://doi.org/10.1093/oso/9780198520597.001.0001>
- J. F. Marko and E. D. Siggia, "Stretching DNA", *Macromolecules* 28(26) (1995), 8759–8770, Sec. II ("$R_0^2 = bL$, where $b$ is the Kuhn statistical monomer size"; for the worm-like chain $b = 2A$). <https://doi.org/10.1021/ma00130a008>
