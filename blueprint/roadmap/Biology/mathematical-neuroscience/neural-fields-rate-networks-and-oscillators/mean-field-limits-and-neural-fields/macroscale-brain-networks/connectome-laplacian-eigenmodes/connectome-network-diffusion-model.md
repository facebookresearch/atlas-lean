# Eigenmode relaxation of the connectome network diffusion model

The Raj–Abdelnour network diffusion ODE driven by the normalized connectome Laplacian has an exact spectral solution in which each non-stationary structural eigenmode decays exponentially at rate proportional to its eigenvalue.

**Theorem.** Let $\mathcal{L} = \sum_{k=1}^N \lambda_k u_k u_k^\top$ be the symmetric normalized Laplacian of a connected structural connectome ($0 = \lambda_1 < \lambda_2 \le \dots \le \lambda_N \le 2$), and let $\beta > 0$ be a diffusivity constant. For any initial regional activity or pathology vector $x_0 \in \mathbb{R}^N$, the unique global solution on $[0, \infty)$ of the *connectome network diffusion equation*

$$
\frac{dx}{dt} = -\beta\, \mathcal{L} x(t), \qquad x(0) = x_0
$$

is given by the heat-kernel eigenmode expansion

$$
x(t) = e^{-\beta t \mathcal{L}} x_0 = (u_1^\top x_0)\, u_1 + \sum_{k=2}^N e^{-\beta \lambda_k t}\, (u_k^\top x_0)\, u_k.
$$

**Derivation.** Because $\mathcal{L}$ is real symmetric with orthonormal eigenvectors $u_k$, the modal coordinates $c_k(t) = u_k^\top x(t)$ decouple into independent scalar ODEs $\dot{c}_k = -\beta\lambda_k c_k$ with solutions $c_k(t) = e^{-\beta\lambda_k t} c_k(0)$. Since the connectome is connected, $\lambda_1 = 0$ is simple and $\lambda_2 > 0$, giving exponential convergence to the $\lambda_1$ projection.

## Depends on

- [Connected-component multiplicity and bipartiteness of the normalized connectome Laplacian](connectome-normalized-laplacian-multiplicity-and-bipartiteness.md)

## Proof depends on

- [Connected-component multiplicity and bipartiteness of the normalized connectome Laplacian](connectome-normalized-laplacian-multiplicity-and-bipartiteness.md)

## Expansion

Derived here, not stated in the cited sources: consequently, $x(t)$ converges exponentially as $t \to \infty$ to the square-root-degree steady profile $(u_1^\top x_0)u_1$ (proportional to $D^{1/2}\mathbf{1}$) with worst-case decay bound $\|x(t) - x_\infty\|_2 \le e^{-\beta\lambda_2 t}\|x_0 - x_\infty\|_2$ (where $x_\infty = (u_1^\top x_0) u_1$), and higher-frequency eigenmodes ($\lambda_k > \lambda_j$) relax strictly faster on mode timescales $\tau_k = (\beta \lambda_k)^{-1}$.

## Sources

- A. Raj, A. Kuceyeski, and M. Weiner, "A network diffusion model of disease progression in dementia," *Neuron* 73(6) (2012), 1204–1215, Eqs. 2–5. <https://doi.org/10.1016/j.neuron.2011.12.040>
- F. Abdelnour, H. U. Voss, and A. Raj, "Network diffusion accurately models the relationship between structural and functional brain connectivity networks," *NeuroImage* 90 (2014), 335–347, §2.4, Eqs. 4–5. <https://doi.org/10.1016/j.neuroimage.2013.12.039>
