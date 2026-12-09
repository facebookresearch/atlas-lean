# Stable fixed points maximize mean fitness

This page concerns selection at one locus with many alleles in a diploid population. It asks how the Lyapunov notions of stability (stable and asymptotically stable) for fixed points of the selection map relate to the mean fitness of the population.

Consider one locus with $n$ alleles in a randomly mating diploid population. Let $A \in \mathbb{R}^{n\times n}$ be a symmetric fitness matrix with positive entries, with $A_{ij}$ the fitness of genotype $ij$. Let $\mathbf{x} \in \Delta_n$ be the vector of allele frequencies, where $\Delta_n = \{\mathbf{x} \in \mathbb{R}^n : x_i \ge 0,\ \sum_i x_i = 1\}$. Selection acts by the map $f : \Delta_n \to \Delta_n$,

$$
x_i' = f_i(\mathbf{x}) = x_i\,\frac{(A\mathbf{x})_i}{\mathbf{x}^{\top}A\mathbf{x}}, \qquad i = 1,\dots,n,
$$

a discrete replicator dynamics for the symmetric coordination game $(A,A)$, whose potential is the mean fitness $\pi(\mathbf{x}) = \mathbf{x}^{\top}A\mathbf{x}$.

- $\mathbf{x}$ is a fixed point of $f$ iff $(A\mathbf{x})_i = \mathbf{x}^{\top}A\mathbf{x}$ for every $i$ with $x_i > 0$.
- A fixed point $\mathbf{x}$ is **stable** if trajectories of $f$ that start close enough to $\mathbf{x}$ stay close to $\mathbf{x}$ for all time. That is, for every neighbourhood $U$ of $\mathbf{x}$ in $\Delta_n$ there is a neighbourhood $V$ with $f^t(V) \subseteq U$ for all $t \ge 0$.
- A fixed point $\mathbf{x}$ is **asymptotically stable** if it is stable and, moreover, every trajectory that starts close enough to $\mathbf{x}$ converges to $\mathbf{x}$.
- $\mathbf{x}$ is a **local maximum** of $\pi$ on $\Delta_n$ if $\pi(\mathbf{y}) \le \pi(\mathbf{x})$ for all $\mathbf{y} \in \Delta_n$ in some neighbourhood of $\mathbf{x}$. It is a **strict** local maximum if $\pi(\mathbf{y}) < \pi(\mathbf{x})$ for all such $\mathbf{y} \ne \mathbf{x}$.

**Theorem.** For every symmetric $A$, a fixed point is stable iff it is a local maximum of $\pi$ on $\Delta_n$ and asymptotically stable iff it is a strict local maximum.

## Expansion

The characterization of stable fixed points as local maxima of mean fitness is the Baum–Eagon / Lyubich fundamental theorem for this dynamics: $\pi$ strictly increases along non-fixed orbits.

## Sources

- Ruta Mehta, Ioannis Panageas, Georgios Piliouras, Sadra Yazdanbod, "The Complexity of Genetic Diversity", in *24th Annual European Symposium on Algorithms (ESA 2016)*, LIPIcs 57 (2016), 65:1–65:17, <https://doi.org/10.4230/LIPIcs.ESA.2016.65>; preprint arXiv:1411.6322, <https://doi.org/10.48550/arXiv.1411.6322>. Numbering of arXiv v2: Section 4, Theorem 4.7 (credited there to Lyubich, §9.4.7).
