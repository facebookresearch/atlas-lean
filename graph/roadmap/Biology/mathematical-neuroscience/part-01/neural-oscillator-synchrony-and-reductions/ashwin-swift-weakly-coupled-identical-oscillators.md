# Ashwin-Swift dynamics of N weakly coupled identical oscillators

For $N$ identical weakly coupled oscillators with all-to-all symmetry, the averaged phase dynamics are $S_N \times \mathbb{T}^1$ equivariant; symmetry forces in-phase, splay and cluster solutions, classifies their isotropy, and allows robust heteroclinic cycles when $N \ge 4$.

Let $\dot\theta_i = \omega + \varepsilon \sum_{j \ne i} h(\theta_j - \theta_i)$, $i = 1, \dots, N$, $N \ge 2$, be the first-order (truncated) averaged phase equations of $N$ identical oscillators with all-to-all identical coupling, $h$ smooth and $2\pi$-periodic, $\varepsilon > 0$; this vector field on $\mathbb{T}^N$ commutes with permutations of the oscillators and with the diagonal phase shift. The eigenvalue below is exact for this truncated system and the leading term for the full averaged system, whose remainder is $O(\varepsilon^2)$ in $C^1$.

**Theorem (Ashwin and Swift, 1992).** Under the hypotheses above, the dynamics are equivariant under $\Gamma = S_N \times \mathbb{T}^1$; fixed-point subspaces of isotropy subgroups are invariant; isotropy subgroups whose fixed-point subspace is a single $\mathbb{T}^1$-orbit, namely those of the in-phase state, of the splay states $\theta_k = \Omega t + 2\pi k/N$ and of the symmetric cluster states with isotropy $(S_{N/n})^n \rtimes \mathbb{Z}_n$ for $n \mid N$, force periodic solutions for every $h$, while other isotropy subgroups only give invariant cluster subspaces; and the transverse eigenvalue of the in-phase state, of multiplicity $N - 1$, is

$$
\lambda_{\mathrm{sync}} = -\varepsilon N h'(0) \quad (\text{multiplicity } N - 1) ,
$$

and for $N \ge 4$ there are open sets of coupling functions with robust heteroclinic cycles connecting cluster states within fixed-point subspaces.

## Depends on

None.

## Proof depends on

- [Malkin's theorem on phase reduction of weakly coupled oscillators](../../coupled-oscillators/malkins-theorem-phase-reduction-of-weakly-coupled-oscillators.md)
- [Sink condition for robust regular heteroclinic cycles](../../neural-fields-rate-networks-and-oscillators/neural-networks-fields-and-perception/robust-heteroclinic-cycles-in-neural-networks/sink-condition-for-robust-regular-heteroclinic-cycles.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Averaged phase dynamics and their S_N x T^1 symmetry.
2. Isotropy subgroups, fixed-point subspaces and the symmetry-forced periodic solutions.
3. Stability of in-phase, splay and cluster states and robust heteroclinic cycles for N >= 4.

## Sources

- [P. Ashwin and J. W. Swift, *The dynamics of n weakly coupled identical oscillators*, J. Nonlinear Sci. 2 (1992), 69-108](https://doi.org/10.1007/BF02429852)
