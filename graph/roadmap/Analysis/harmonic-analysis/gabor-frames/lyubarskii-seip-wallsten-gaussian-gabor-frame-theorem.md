# Lyubarskii–Seip–Wallstén theorem for Gaussian Gabor frames

For the Gaussian window $g(t) = e^{-\pi t^2}$ (equivalently any dilated Gaussian $e^{-\pi c t^2}$, $c > 0$), the lattice Gabor system $\mathcal{G}(g, a, b)$ is a frame for $L^2(\mathbb{R})$ if and only if the lattice covolume satisfies $ab < 1$, and a Riesz sequence if and only if $ab > 1$.

Let $g(t) = e^{-\pi t^2}$ on $\mathbb{R}$, and let $\Lambda \subset \mathbb{R}^2$ be any full-rank lattice with covolume $|\Lambda| > 0$ (in particular, $\Lambda = a \mathbb{Z} \times b \mathbb{Z}$ with $a, b > 0$ and $|\Lambda| = ab$). Then:

1. $\mathcal{G}(g, \Lambda)$ is a frame for $L^2(\mathbb{R})$ if and only if $|\Lambda| < 1$ (for rectangular lattices, $ab < 1$).
2. $\mathcal{G}(g, \Lambda)$ is a Riesz sequence in $L^2(\mathbb{R})$ if and only if $|\Lambda| > 1$ (for rectangular lattices, $ab > 1$).
3. At the critical covolume $|\Lambda| = 1$ ($ab = 1$), $\mathcal{G}(g, \Lambda)$ is complete in $L^2(\mathbb{R})$ (every function orthogonal to $\mathcal{G}(g, \Lambda)$ vanishes, by uniqueness of zeros of $\mathcal{F}^2(\mathbb{C})$ modulo the Weierstrass sigma function) yet is neither a frame nor a Riesz sequence.

The frame and Riesz-sequence equivalences follow immediately from the Bargmann-transform equivalence with sampling and interpolation sets in $\mathcal{F}^2(\mathbb{C})$, the Seip–Wallstén density characterizations, and the fact that every full-rank lattice $\Lambda \subset \mathbb{R}^2$ is uniformly separated with $D^-(\tilde{\Lambda}) = D^+(\tilde{\Lambda}) = |\Lambda|^{-1}$.

## Depends on

- [Gabor system and Gabor frame operator](gabor-system-and-frame-operator.md)
- [Beurling density in phase space](beurling-density-in-phase-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Seip–Wallstén characterization of Bargmann–Fock sampling sets](seip-bargmann-fock-sampling-characterization.md)
- [Seip–Wallstén characterization of Bargmann–Fock interpolation sets](seip-bargmann-fock-interpolation-characterization.md)

## Proof depends on

- [Beurling density in phase space](beurling-density-in-phase-space.md)
- [Bargmann–Fock sampling and interpolation sets](bargmann-fock-sampling-and-interpolation-sets.md)
- [Seip–Wallstén characterization of Bargmann–Fock sampling sets](seip-bargmann-fock-sampling-characterization.md)
- [Seip–Wallstén characterization of Bargmann–Fock interpolation sets](seip-bargmann-fock-interpolation-characterization.md)
- [Amalgam and Feichtinger-algebra Balian–Low theorem](amalgam-balian-low-theorem.md)

## Sources

- Y. I. Lyubarskii, *Frames in the Bargmann space of entire functions*, Adv. Soviet Math. 11 (1992), 167–180, Theorem 1, [doi:10.1090/advsov/011/08](https://doi.org/10.1090/advsov/011/08).
- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space I*, J. Reine Angew. Math. 429 (1992), 91–106, Theorem 1.1, [doi:10.1515/crll.1992.429.91](https://doi.org/10.1515/crll.1992.429.91).
- K. Seip and R. Wallstén, *Density theorems for sampling and interpolation in the Bargmann–Fock space II*, J. Reine Angew. Math. 429 (1992), 107–113, [doi:10.1515/crll.1992.429.107](https://doi.org/10.1515/crll.1992.429.107).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 7, §7.5, Theorem 7.5.3, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
