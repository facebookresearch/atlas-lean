# Shockley Criterion for Surface States of a Semi-Infinite Dimerized Chain

In a semi-infinite tight-binding crystal a surface state is a normalizable eigenvector decaying into the bulk with complex Bloch wavevector, at an energy outside the bulk bands. In the dimerized chain such a state exists exactly when the bulk gap is inverted.

**Shockley chain.** Let $v,w\in\mathbb{R}\setminus\{0\}$ with $|v|\neq|w|$, and let $H_S$ act on $\psi=(\psi_{A,n},\psi_{B,n})_{n\ge0}$ in $\ell^2$ by

$$
(H_S\psi)_{A,n}=v\,\psi_{B,n}+w\,\psi_{B,n-1},\qquad (H_S\psi)_{B,n}=v\,\psi_{A,n}+w\,\psi_{A,n+1},
$$

with $\psi_{B,-1}=0$, so the crystal ends with a complete $A$–$B$ cell. The bulk bands of the two-sided chain are $\pm\big[\,\big||v|-|w|\big|,\,|v|+|w|\,\big]$, separated by the gap $|E|<\big||v|-|w|\big|$. Then $H_S$ has a surface state if and only if $|v|<|w|$. In that case its only eigenvalue is $E=0$, it is simple, and the eigenvector is $\psi_{A,n}=(-v/w)^n$, $\psi_{B,n}=0$.

**Matching condition.** In this model every eigenvalue lies in a bulk gap; there the bulk recurrence has, up to scale, exactly one solution decaying as $n\to\infty$, of the form $z^n$ times a fixed cell vector with $|z|<1$, and $E$ is a surface-state energy exactly when this decaying solution also satisfies the boundary row at $n=0$. This is the discrete form of matching the logarithmic derivative of the evanescent Bloch wave to the surface solution.

## Context

Surface states set the electronic structure an adsorbate meets at a crystal face. The strong-perturbation (Tamm) mechanism and the inverted crossed-band (Shockley) mechanism are the two classical routes to them, and the second is the prototype of boundary modes enforced by bulk band inversion.

## Depends on

None.

## Proof depends on

None.

## Expansion

For $n\ge1$ the eigenvalue equation is a constant-coefficient recurrence whose characteristic roots satisfy $z_1z_2=1$; for $E$ in a band both roots lie on the unit circle, so no nonzero $\ell^2$ solution exists, while for $E$ in a gap exactly one root has $|z|<1$. For the Shockley chain the boundary row $E\psi_{A,0}=v\psi_{B,0}$ is compatible with the bulk relation $E\psi_{A,n}=(v+w/z)\psi_{B,n}$ only if $\psi_{B,n}\equiv0$, which forces $E=0$ and $\psi_{A,n+1}=-(v/w)\psi_{A,n}$. Self-adjointness excludes non-real eigenvalues and $\|H_S\|\le|v|+|w|$ excludes energies beyond the outer band edges. The prerequisites are the spectra of two-sided periodic Jacobi operators via the discrete Fourier transform, the classification of $\ell^2$ solutions of linear recurrences, and the transfer-matrix lemma that the decaying solution space in a gap is one-dimensional.

## Sources

- [W. Shockley, On the surface states associated with a periodic potential, Phys. Rev. 56 (1939) 317–323](https://doi.org/10.1103/PhysRev.56.317)
