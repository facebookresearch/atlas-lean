# Multiscale coarse-graining and self-organized criticality scaling limits

A central frontier of complex systems science connects microscopic local update rules to universal macroscopic scaling laws and emergent coarse-grained descriptions: rigorous scaling limits of driven Abelian sandpiles on $\mathbb{Z}^d$, quantitative approximate lumpability under Markov coarse-graining, and information-theoretic measures of causal emergence across scales.

## Statement

This frontier umbrella gathers three tightly linked multiscale emergence problems extending the exact finite-graph and equilibrium results of this topic:

1. (**Scaling limits of Abelian sandpiles on $\mathbb{Z}^d$.**) On the integer lattice $\mathbb{Z}^d$ ($d \ge 2$), rescaled odometers of the $n$-chip single-source Abelian sandpile on a constant background $h \le 2d - 2$ converge uniformly to the viscosity solution of an obstacle problem with an integer-superharmonic Hessian constraint (Pegden and Smart), whose $d = 2$ pattern exhibits an Apollonian circle-packing structure (Levine, Pegden, and Smart), whereas the divisible-sandpile and rotor-router analogs converge to a Euclidean ball (Levine and Peres). For the stationary driven Bak–Tang–Wiesenfeld sandpile, the upper critical dimension is $d_c = 4$, rigorous mean-field avalanche-exponent bounds are established for $d \ge 5$ (Bhupatiraju, Hanson, and Járai; Hutchcroft), and exact exponents in $d = 2, 3$ remain open.
2. (**Approximate Markov lumpability and spectral coarse-graining.**) Beyond exact strong lumpability ($P V = V P'$), quantifying the error between a projected micro-chain $\varphi(X_t)$ and a reduced macro-Markov chain in terms of the spectral gap of fast intra-block relaxation and the intertwining defect $\|P V - V P'\|$ provides rigorous conditions under which coarse-grained macro-dynamics are nearly autonomous.
3. (**Information-theoretic causal emergence across scales.**) Given a finite Markov kernel $P$ on micro-states $S$ and a coarse-graining map $\varphi : S \to S'$, characterizing when macro-level effective information or synergistic predictive information strictly exceeds micro-level bounds (Hoel, Albantakis, and Tononi; Rosas et al.) requires separating noise-averaging lumpability gains from true dynamical synergy.

## Expansion

This frontier umbrella splits into the following self-contained components:

- **Sandpile PDE scaling limit:** state the discrete Laplacian obstacle problem on $\mathbb{Z}^d$ and the Pegden–Smart convergence theorem for the rescaled odometer of $n$-chip point-source sandpiles, together with the Levine–Pegden–Smart Apollonian characterization in $d = 2$ and the Levine–Peres ball limit for divisible sandpiles.
- **High-dimensional sandpile critical exponents ($d \ge 5$):** develop the connection between the stationary Abelian sandpile (upper critical dimension $d_c = 4$), uniform spanning forests (via the Majumdar–Dhar bijection), and the Bhupatiraju–Hanson–Járai and Hutchcroft mean-field avalanche-exponent bounds for $d \ge 5$.
- **Perturbative lumpability error bounds:** prove explicit finite-time and stationary total-variation bounds for a coarse-grained chain $\varphi(X_t)$ with nonzero intertwining residual $\|P V - V P'\|_\infty \le \delta$, extending exact strong lumpability.
- **Effective information and dynamical emergence inequalities:** state and prove sharp finite-state bounds comparing micro- and macro-level mutual information under deterministic coarse-graining maps $\varphi : S \to S'$ and characterize when strict macro-dominance occurs.

## Depends on

- [Dhar's burning algorithm for recurrent sandpiles](dhar-burning-algorithm.md)
- [Majumdar–Dhar burning bijection with spanning trees](majumdar-dhar-burning-bijection.md)
- [Minimal sufficiency of causal states](minimal-sufficiency-of-causal-states.md)
- [Strong lumpability onto the image of a finite Markov chain](../../../Probability/markov-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md)

## Proof depends on

- [Majumdar–Dhar burning bijection with spanning trees](majumdar-dhar-burning-bijection.md)
- [Avalanche Green-function identity for the stationary Abelian sandpile](sandpile-avalanche-green-function-identity.md)
- [Minimal sufficiency of causal states](minimal-sufficiency-of-causal-states.md)
- [Strong lumpability onto the image of a finite Markov chain](../../../Probability/markov-chains/finite-markov-chains/strong-lumpability-of-finite-markov-chains.md)

## Sources

- P. Bak, C. Tang, and K. Wiesenfeld, ["Self-organized criticality: An explanation of the $1/f$ noise"](https://doi.org/10.1103/PhysRevLett.59.381), *Physical Review Letters* 59 (1987), no. 4, 381–384.
- L. Levine and Y. Peres, ["Strong spherical asymptotics for rotor-router aggregation and the divisible sandpile"](https://doi.org/10.1007/s11118-008-9104-6), *Potential Analysis* 30 (2009), 1–27.
- W. Pegden and C. K. Smart, ["Convergence of the Abelian sandpile"](https://doi.org/10.1215/00127094-2079677), *Duke Mathematical Journal* 162 (2013), no. 4, 627–642.
- L. Levine, W. Pegden, and C. K. Smart, ["Apollonian structure in the Abelian sandpile"](https://doi.org/10.1007/s00039-016-0358-7), *Geometric and Functional Analysis* 26 (2016), no. 1, 306–336; and ["The Apollonian structure of integer superharmonic matrices"](https://doi.org/10.4007/annals.2017.186.1.1), *Annals of Mathematics* 186 (2017), no. 1, 1–67.
- S. Bhupatiraju, J. Hanson, and A. A. Járai, ["Inequalities for critical exponents in $d$-dimensional sandpiles"](https://doi.org/10.1214/17-EJP111), *Electronic Journal of Probability* 22 (2017), paper no. 85, 1–51.
- T. Hutchcroft, ["Universality of high-dimensional spanning forests and sandpiles"](https://doi.org/10.1007/s00440-019-00923-3), *Probability Theory and Related Fields* 176 (2020), no. 1–2, 533–597.
- E. P. Hoel, L. Albantakis, and G. Tononi, ["Quantifying causal emergence shows that macro can beat micro"](https://doi.org/10.1073/pnas.1314922110), *Proceedings of the National Academy of Sciences* 110 (2013), no. 49, 19790–19795.
- F. E. Rosas, P. A. M. Mediano, H. J. Jensen, A. K. Seth, A. B. Barrett, R. L. Carhart-Harris, and D. Bor, ["Reconciling emergences: An information-theoretic approach to identify causal emergence in multivariate data"](https://doi.org/10.1371/journal.pcbi.1008289), *PLoS Computational Biology* 16 (2020), no. 12, e1008289.
