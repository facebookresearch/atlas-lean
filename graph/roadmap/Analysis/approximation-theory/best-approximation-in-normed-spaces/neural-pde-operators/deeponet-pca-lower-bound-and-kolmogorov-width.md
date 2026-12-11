# DeepONet PCA lower bound and Kolmogorov width

Because every DeepONet with $p$ trunk functions maps into a $p$-dimensional affine subspace of the output Hilbert space $\mathcal{Y}$, its $L^2(\mu)$ error is bounded below by the square root of the spectral tail $\sum_{k=p+1}^\infty \lambda_k$ of the centered pushforward covariance operator $\Gamma_\nu$, achieved precisely by orthogonal projection onto an optimal $p$-dimensional affine subspace.

Let $\mathcal{X}$ be a Banach space, let $\mathcal{Y}$ be a separable Hilbert space (e.g., $\mathcal{Y} = L^2(D')$), let $\mu$ be a Borel probability measure on $\mathcal{X}$, and let $\mathcal{G}^\dagger : \mathcal{X} \to \mathcal{Y}$ be Borel measurable with finite second moment under $\mu$. Let $\nu = \mathcal{G}^\dagger_\# \mu$ be the pushforward probability measure on $\mathcal{Y}$ with mean $\bar{v} = \int_{\mathcal{Y}} v\,d\nu(v)$ and centered covariance operator

$$
\Gamma_\nu = \int_{\mathcal{Y}} (v - \bar{v}) \otimes (v - \bar{v}) \,d\nu(v),
$$

which is compact, self-adjoint, positive semidefinite, and trace-class with eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge 0$ counted with multiplicity and orthonormal eigenbasis $\{\phi_k\}_{k=1}^\infty$.

Then for **every** DeepONet $\mathcal{N} = \mathcal{R} \circ \mathcal{A} \circ \mathcal{E}$ with latent trunk dimension $p \ge 1$ (regardless of encoder count $m$ or branch network size),

$$
\operatorname{Err}_{L^2(\mu)}(\mathcal{N}) \ge \inf_{V_p} \left( \int_{\mathcal{Y}} \operatorname{dist}_{\mathcal{Y}}(v, V_p)^2\,d\nu(v) \right)^{1/2} = \left( \sum_{k = p + 1}^{\infty} \lambda_k \right)^{1/2},
$$

where the infimum ranges over all $p$-dimensional affine subspaces $V_p \subset \mathcal{Y}$. The subspace $V_p^* = \bar{v} + \operatorname{span}\{\phi_1, \dots, \phi_p\}$ attains this minimum (and is the unique optimal $p$-dimensional affine subspace whenever $\lambda_p > \lambda_{p+1}$); equality is attained by a DeepONet $\mathcal{N}$ if and only if $\mathcal{N}(u)$ equals the orthogonal projection of $\mathcal{G}^\dagger(u)$ onto an optimal $p$-dimensional affine subspace for $\mu$-a.e. $u$. In particular, slow spectral decay of $\Gamma_\nu$ (as occurs for shock-forming conservation laws such as inviscid Burgers' equation; Lanthaler–Mishra–Karniadakis 2022, Section 4.4) enforces a trunk-width bottleneck independent of encoder or branch size.

## Depends on

- [DeepONet architecture and encode–approximate–reconstruct decomposition](deeponet-architecture-and-encode-process-decode.md)

## Proof depends on

- [DeepONet architecture and encode–approximate–reconstruct decomposition](deeponet-architecture-and-encode-process-decode.md)

## Sources

- [S. Lanthaler, S. Mishra and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning framework in infinite dimensions*, Trans. Math. Appl. 6(1) (2022), tnac001](https://doi.org/10.1093/imatrm/tnac001), Section 3, Theorem 3.4 and Section 4.4.
