# DeepONet PCA lower bound

Because every DeepONet with $p$ trunk functions maps into a $p$-dimensional affine subspace of the output space $L^2(U)$, its $L^2(\mu)$ error is bounded below by the square root of the spectral tail $\sum_{k=p+1}^\infty \lambda_k$ of the centered pushforward covariance operator $\Gamma_\nu$.

Let $U \subset \mathbb{R}^n$ be a bounded domain, let $\mathcal{X}$ be a Banach space, let $\mu$ be a Borel probability measure on $\mathcal{X}$, and let $\mathcal{G}^\dagger : \mathcal{X} \to L^2(U)$ be Borel measurable with finite second moment under $\mu$. Let $\nu = \mathcal{G}^\dagger_\# \mu$ be the pushforward probability measure on $L^2(U)$ with mean $\bar{v} = \int_{L^2(U)} v\,d\nu(v)$ and centered covariance operator

$$
\Gamma_\nu = \int_{L^2(U)} (v - \bar{v}) \otimes (v - \bar{v}) \,d\nu(v),
$$

which is compact, self-adjoint, positive semidefinite, and trace-class with eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge 0$ counted with multiplicity and orthonormal eigenbasis $\{\phi_k\}_{k=1}^\infty$.

Then for **every** DeepONet $\mathcal{N} = \mathcal{R} \circ \mathcal{A} \circ \mathcal{E}$ with latent trunk dimension $p \ge 1$ (regardless of encoder count $m$ or branch network size),

$$
\operatorname{Err}_{L^2(\mu)}(\mathcal{N}) \ge \inf_{V_p} \left( \int_{L^2(U)} \operatorname{dist}_{L^2(U)}(v, V_p)^2\,d\nu(v) \right)^{1/2} = \left( \sum_{k = p + 1}^{\infty} \lambda_k \right)^{1/2},
$$

where the infimum ranges over all $p$-dimensional affine subspaces $V_p \subset L^2(U)$, and is attained by $V_p^* = \bar{v} + \operatorname{span}\{\phi_1, \dots, \phi_p\}$.

## Remarks

The source's claims beyond the statement above. Lanthaler, Mishra, and Karniadakis (arXiv:2102.09618, Section 3, after equation (3.24)) note that "the spectral decay rate of the covariance operator essentially determines how low the approximation error of DeepONets can be for a given output dimension $p$."

## Depends on

- [DeepONet architecture and encode–approximate–reconstruct decomposition](deeponet-architecture-and-encode-process-decode.md)

## Proof depends on

- [DeepONet architecture and encode–approximate–reconstruct decomposition](deeponet-architecture-and-encode-process-decode.md)

## Sources

- [S. Lanthaler, S. Mishra and G. E. Karniadakis, *Error estimates for DeepONets: a deep learning framework in infinite dimensions*, Trans. Math. Appl. 6(1) (2022), tnac001](https://doi.org/10.1093/imatrm/tnac001), Section 3 (Theorems 3.6, 3.10, 3.12, and 3.14 in arXiv:2102.09618).
