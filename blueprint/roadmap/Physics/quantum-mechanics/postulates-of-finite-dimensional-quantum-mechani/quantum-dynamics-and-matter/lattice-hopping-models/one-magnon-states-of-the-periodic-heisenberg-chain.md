# One-magnon states of the periodic Heisenberg chain

On a ring of $N\ge3$ spins one-half with nearest-neighbour coupling $-\tfrac A2\,\sigma_n\cdot\sigma_{n+1}$, the states with exactly one reversed spin span an invariant subspace on which the Hamiltonian hops the reversed spin between neighbours, and its plane-wave combinations are eigenstates of energy $E_g+2A(1-\cos k)$.

**Theorem.** Let $N\ge3$, $A\in\mathbb R$, and on $(\mathbb C^2)^{\otimes N}$, with sites indexed by $\mathbb Z/N\mathbb Z$, let

$$
H=-\frac A2\sum_{n\in\mathbb Z/N\mathbb Z}\sigma_n\cdot\sigma_{n+1},\qquad \sigma_n\cdot\sigma_{n+1}=\sum_{j=1}^3\sigma^{(j)}_n\sigma^{(j)}_{n+1},
$$

where $\sigma^{(j)}_n$ is the Pauli matrix $\sigma_j$ acting on site $n$. Let $|0\rangle$ be the product of spin-up vectors (eigenvalue $+1$ of $\sigma_3$) at all sites, and $|x_m\rangle$ the product state with spin down at site $m$ and up elsewhere. Then, with $E_g=-NA/2$:

1. $H|0\rangle=E_g|0\rangle$;
2. $H|x_m\rangle=(E_g+2A)|x_m\rangle-A\big(|x_{m+1}\rangle+|x_{m-1}\rangle\big)$ for every $m$;
3. for $k\in\frac{2\pi}N\mathbb Z$, the vector $|k\rangle=N^{-1/2}\sum_me^{ikm}|x_m\rangle$ satisfies $H|k\rangle=\big(E_g+2A(1-\cos k)\big)|k\rangle$, and the $N$ distinct vectors $|k\rangle$ form an orthonormal basis of the span of the $|x_m\rangle$;
4. if $A>0$, $E_g$ is the least eigenvalue of $H$.

For $A>0$, the dispersion function $E(k)=E_g+2A(1-\cos k)$ takes values in $[E_g,E_g+4A]$ for every real $k$, and $\lim_{k\to0,\,k\ne0}(E(k)-E_g)/k^2=A$. At fixed $N$, the momenta in item 3 are the discrete values $k=2\pi q/N$, $q\in\mathbb Z$. Restricted to the one-flip states, $H$ is a periodic tight-binding chain of $N$ sites with site energy $E_g+2A$ and hopping amplitude $A$, as in the [tight-binding chain with a single impurity site](tight-binding-chain-with-a-single-impurity.md) without the impurity and with periodic ends.

## Expansion

Statement prerequisites:

- [Spin-1/2 matrix Jx](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jx.md)
- [Spin-1/2 matrix Jy](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jy.md)
- [Spin-1/2 matrix Jz](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jz.md)

Proof prerequisites:

- [Spin-1/2 matrix Jx](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jx.md)
- [Spin-1/2 matrix Jy](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jy.md)
- [Spin-1/2 matrix Jz](../../../../../Chemistry/quantum-chemistry-and-spectroscopy/angular-momentum-rigid-rotor-and-hydrogen-like-a/spin-half-jz.md)

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Vol. III, New Millennium Edition, online edition, California Institute of Technology, Section 15-1 ([official online edition](https://www.feynmanlectures.caltech.edu/III_15.html#Ch15-S1)); the source writes the chain Hamiltonian through the spin-exchange operator, derives the action on a single reversed spin in its Eq. (15.6) for an infinite chain with the ground energy shifted to zero, and finds the spin-wave dispersion.
