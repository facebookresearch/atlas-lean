# Faddeev Three-Body Equations Theorem

For three particles with short-range pair forces, splitting the transition operator into Faddeev components gives equations with a connected kernel, a finite power of which is compact, so three-body elastic, rearrangement and breakup amplitudes are uniquely determined at non-exceptional energies.

Let three particles interact through real pair potentials $V_1,V_2,V_3$, where $V_i$ acts between the pair not containing particle $i$, with $V=V_1+V_2+V_3$, on $L^2(\mathbb{R}^6)$ after removing the center of mass. Assume Faddeev's conditions: each $V_i$ is locally bounded away from coincidence, $|V_i(x)|\le C(1+|x|)^{-3-\epsilon}$ for some $\epsilon>0$, and its Fourier transform is Hoelder continuous with $|\hat{V}_i(p)|\le C(1+|p|)^{-1-\epsilon}$. Let $H_0$ be the free three-body kinetic energy, $G_0(z)=(z-H_0)^{-1}$, $t_i(z)=V_i+V_iG_0(z)t_i(z)$ the pair transition operators embedded in three-body space, and $T(z)=V+VG_0(z)T(z)$.

1. For $z\in\mathbb{C}\setminus\mathbb{R}$, define the Faddeev components $T^{(i)}(z)=V_i+V_iG_0(z)T(z)$. They satisfy

    $$
    T^{(i)}(z)=t_i(z)+t_i(z)\,G_0(z)\left(T^{(j)}(z)+T^{(k)}(z)\right), \qquad \{i,j,k\}=\{1,2,3\},
    $$

    and $T(z)=T^{(1)}(z)+T^{(2)}(z)+T^{(3)}(z)$. Conversely, any solution of this system with the same inhomogeneous terms sums to $T(z)$.

2. The kernel operator $\mathcal{K}(z)=\left((1-\delta_{ij})\,t_i(z)G_0(z)\right)_{i,j=1}^3$ is not compact, but some finite power $\mathcal{K}(z)^m$ is compact on the Banach space of Hoelder-continuous momentum-space kernels used by Faddeev, and this persists for boundary values $z=E+i0$ with $E$ outside a closed exceptional set $\mathcal{E}\subset\mathbb{R}$ of Lebesgue measure zero containing the three-body eigenvalues and the two-body thresholds.

3. Consequently, for $E\notin\mathcal{E}$ the Faddeev system has a unique solution, the boundary values $T^{(i)}(E+i0)$ exist, and the on-shell elastic, rearrangement and breakup amplitudes are well defined; the three-body wave operators are asymptotically complete.

## Context

The Faddeev equations are the rigorous foundation of three-body scattering theory and of quantum reactive scattering for atom-diatom systems, where rearrangement channels make the naive Lippmann-Schwinger equation ill-posed.

## Depends on

- [Lippmann-Schwinger Scattering-State Theorem](lippmann-schwinger-equation.md)

## Proof depends on

- [Lippmann-Schwinger Scattering-State Theorem](lippmann-schwinger-equation.md)

## Expansion

Part 1 is algebra: substitute $T=\sum_iT^{(i)}$ into the definition of $T^{(i)}$, move the $V_iG_0T^{(i)}$ term to the left and invert $1-V_iG_0$ using the two-body Lippmann-Schwinger equation. The disconnected diagrams $t_iG_0$ contain delta functions in the spectator momentum, which is why the original kernel $VG_0$ is not compact; the off-diagonal structure ensures that in $\mathcal{K}^m$ every term contains at least two different pair interactions, which produces a connected, integrable momentum-space kernel. Compactness then gives the Fredholm alternative, and the exceptional set consists of energies where the homogeneous system has nontrivial solutions or the pair operators are singular. Prerequisites are two-body T-matrix bounds in Hoelder spaces, the connectedness estimates for iterated kernels, analytic Fredholm theory for boundary values, and the three-body asymptotic-completeness argument.

## Sources

- S. P. Merkuriev, L. D. Faddeev, Quantum Scattering Theory for Several Particle Systems, Kluwer (1993): [doi:10.1007/978-94-017-2832-4](https://doi.org/10.1007/978-94-017-2832-4)
