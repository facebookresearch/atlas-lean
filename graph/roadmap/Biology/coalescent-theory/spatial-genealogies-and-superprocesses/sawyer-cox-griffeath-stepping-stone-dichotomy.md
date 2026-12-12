# Sawyer and Cox–Griffeath stepping-stone clustering dichotomy

This node covers the spatial-dimension dichotomy of S. Sawyer (1976, 1979) and J. T. Cox and D. Griffeath (1986) for the neutral Kimura–Weiss stepping-stone model (and its dual voter model / coalescing random walks) on $\mathbb{Z}^d$. In the neutral stepping-stone model on $\mathbb{Z}^d$ without mutation, each site holds $N$ (or $1$ in the voter limit) gene copies that update by resampling from neighboring sites according to a symmetric finite-range migration kernel. By coalescing random-walk duality:

1. For $d = 1$ and $d = 2$ (recurrent random walk difference), every pair of lineages eventually coalesces almost surely, so the spatial allele configuration undergoes complete *clustering*: all finite windows converge to local monomorphism (only extremal consensus measures $\delta_{\mathbf{0}}, \delta_{\mathbf{1}}$ are stationary), with cluster-scale growth $\sqrt{t}$ in $d=1$ and $\log t$ fluctuations in $d=2$.
2. For $d \ge 3$ (transient random walk difference), two lineages have positive probability of never coalescing, yielding a one-parameter family of nontrivial translation-invariant ergodic stationary coexistence measures $\nu_p$ indexed by global allele frequency $p \in [0, 1]$.

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Construction of the neutral stepping-stone / voter interacting particle system on $\mathbb{Z}^d$ and its exact duality with coalescing random walks.
2. Proof of the $d \le 2$ vs. $d \ge 3$ recurrence–transience dichotomy characterizing extremal invariant measures (clustering vs. coexistence).
3. Quantitative scaling of local homozygosity and cluster sizes in $d = 1$ and $d = 2$ (Sawyer, 1979; Cox and Griffeath, 1986).

## Sources

- S. Sawyer, "Results for the stepping stone model for migration in population genetics", *The Annals of Probability* 4 (1976), 699–728.
- J. T. Cox and D. Griffeath, "Diffusive clustering in the two dimensional voter model", *The Annals of Probability* 14 (1986), 347–370.
