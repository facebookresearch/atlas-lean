# Dawes–Gog onset of oscillatory dynamics in multi-strain models

For $n$ strains arranged symmetrically on a circle of antigenic types, the Jacobian at the symmetric endemic equilibrium is block circulant, so linear stability is decided Fourier mode by Fourier mode, and a simple isolated imaginary pair crossing in a nonsymmetric mode gives a four-dimensional centre eigenspace inside the two reflected Fourier mode subspaces.

Let $n\ge 3$ strains be indexed by $\mathbb{Z}_n$ and let the multi-strain system $\dot u=F(u;\lambda)$, $u=(u_0,\dots,u_{n-1})\in(\mathbb{R}^m)^n$, be smooth and equivariant under the dihedral group $D_n$ acting by cyclic shifts and the reflection $i\mapsto -i$, as when cross-immunity between strains $i$ and $j$ depends only on the circular distance $|i-j|$. Let $u^*(\lambda)$ be the symmetric endemic equilibrium (all strains equal). Its Jacobian is block circulant with $m\times m$ blocks, so in the Fourier basis it is block diagonal with symbols $J_k(\lambda)$, $k\in\mathbb{Z}_n$, and $J_{n-k}=\overline{J_k}$.

**Theorem (Dawes and Gog, 2002).** Under the hypotheses above, $u^*(\lambda)$ is linearly asymptotically stable if and only if every $J_k(\lambda)$ is Hurwitz, and the spectrum of the linearization is the union of the spectra of the $J_k$. Suppose that at $\lambda=\lambda_c$, for one $k\notin\{0,n/2\}$, the purely imaginary eigenvalues of $J_k$ are exactly one simple pair $\pm i\omega$, $\omega>0$, crossing the imaginary axis transversally, that all other eigenvalues of $J_k$ (hence of $J_{n-k}=\overline{J_k}$) have negative real part, and that all eigenvalues of the blocks $J_l$ with $l\notin\{k,n-k\}$ have negative real part. Then the centre eigenspace of the linearization is four-dimensional and contained in the sum of the Fourier mode subspaces for $k$ and $n-k$, on which the cyclic shift acts by

$$
e^{\pm 2\pi ik/n},\qquad\text{so that the linearized flow contains rotating waves }u_{i+1}(t)=u_i\Bigl(t+\frac{kT}{n}\Bigr),\ T=\frac{2\pi}{\omega},
$$

while under the analogous hypotheses for a crossing in $J_0$ (or in $J_{n/2}$ for even $n$), with exactly one simple imaginary pair in that block and all other eigenvalues of all blocks in the open left half-plane, the centre eigenspace is two-dimensional. The source applies $D_n$-equivariant Hopf bifurcation theory to these crossings to obtain branches of rotating and standing waves of strain prevalence, whose existence and stability depend on cubic normal-form coefficients computed for its models.

## Depends on

None.

## Proof depends on

- [Fourier symbol of a block-circulant matrix](../../../../LinearAlgebra/special-matrices/circulant-matrices/block-circulant-matrices/ons-block-symbol.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. $D_n$-symmetric multi-strain model, the symmetric equilibrium and the block-circulant Jacobian.
2. Fourier symbols $J_k$, the spectrum of the linearization and the linear stability test.
3. Centre eigenspaces at a crossing in a nonsymmetric or symmetric mode and the rotating waves of the linearized flow.

## Sources

- [J. H. P. Dawes and J. R. Gog, *The onset of oscillatory dynamics in models of multiple disease strains*, Journal of Mathematical Biology 45 (2002), 471-510](https://doi.org/10.1007/s00285-002-0163-9)
