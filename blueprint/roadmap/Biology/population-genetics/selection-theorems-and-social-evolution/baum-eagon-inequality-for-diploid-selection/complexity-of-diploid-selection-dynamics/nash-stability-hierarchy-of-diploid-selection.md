# Nash stability hierarchy of diploid selection

This page concerns selection at one locus with many alleles in a diploid population. It compares five notions of stability for fixed points of the selection map. Two are dynamical (Lyapunov), one is spectral (linear), and two are game-theoretic (Nash stability in the induced coordination game).

Consider one locus with $n$ alleles in a randomly mating diploid population. Let $A \in \mathbb{R}^{n\times n}$ be a symmetric fitness matrix with positive entries, with $A_{ij}$ the fitness of genotype $ij$. Let $\mathbf{x} \in \Delta_n$ be the vector of allele frequencies, where $\Delta_n = \{\mathbf{x} \in \mathbb{R}^n : x_i \ge 0,\ \sum_i x_i = 1\}$. Selection acts by the map $f : \Delta_n \to \Delta_n$,

$$
x_i' = f_i(\mathbf{x}) = x_i\,\frac{(A\mathbf{x})_i}{\mathbf{x}^{\top}A\mathbf{x}}, \qquad i = 1,\dots,n,
$$

a discrete replicator dynamics for the symmetric coordination game $(A,A)$, in which both players use a mixed strategy in $\Delta_n$ and the strategy pair $(\mathbf{x},\mathbf{y})$ gives each player the payoff $\mathbf{x}^{\top}A\mathbf{y}$. Write $SP(\mathbf{x}) = \{i : x_i > 0\}$ for the support of $\mathbf{x}$.

- $\mathbf{x}$ is a fixed point of $f$ iff $(A\mathbf{x})_i = \mathbf{x}^{\top}A\mathbf{x}$ for every $i$ with $x_i > 0$.
- A fixed point $\mathbf{x}$ is **stable** if trajectories of $f$ that start close enough to $\mathbf{x}$ stay close to $\mathbf{x}$ for all time. It is **asymptotically stable** if, moreover, every trajectory that starts close enough to $\mathbf{x}$ converges to $\mathbf{x}$.
- The Jacobian of $f$ at a fixed point $\mathbf{r}$ is the matrix of partial derivatives of $f$ at $\mathbf{r}$. It is taken after one coordinate $x_t$ with $r_t > 0$ is eliminated through $x_t = 1 - \sum_{i \ne t} x_i$. A fixed point is **linearly stable** if every eigenvalue of the Jacobian of $f$ at it has modulus at most $1$.
- $\mathbf{x}$ is a **symmetric Nash equilibrium** of $(A,A)$ if $(A\mathbf{x})_i \le \mathbf{x}^{\top}A\mathbf{x}$ for every $i$. It is a **strict** symmetric Nash equilibrium if, in addition, $(A\mathbf{x})_i < \mathbf{x}^{\top}A\mathbf{x}$ for every $i \notin SP(\mathbf{x})$.
- Let $SP(\mathbf{x}) = \{s_1,\dots,s_k\}$. The matrix $T(A,\mathbf{x})$ is obtained by restricting $A$ to the support of $\mathbf{x}$ and projecting onto the tangent space of the face. It is the $(k-1)\times(k-1)$ matrix with entries $T(A,\mathbf{x})_{ij} = A_{s_i s_j} + A_{s_k s_k} - A_{s_i s_k} - A_{s_k s_j}$. It is negative semidefinite (definite) iff $\mathbf{y}^{\top}A\mathbf{y} \le 0$ ($< 0$) for every nonzero $\mathbf{y} \in \mathbb{R}^n$ with $\sum_i y_i = 0$ and $y_i = 0$ whenever $x_i = 0$.
- A strategy $\mathbf{x}$ is **(strict) Nash stable** if it is a (strict) symmetric Nash equilibrium of $(A,A)$ and $T(A,\mathbf{x})$ is negative (definite) semidefinite.

**Theorem.** For every symmetric $A$, the sets of points of $\Delta_n$ with these properties satisfy

$$
\text{strict Nash stable} \subseteq \text{asymptotically stable} \subseteq \text{stable} \subseteq \text{Nash stable} = \text{linearly stable},
$$

## Expansion

Nash stability is the first- and second-order optimality condition for the mean fitness $\pi(\mathbf{x}) = \mathbf{x}^{\top}A\mathbf{x}$ on the simplex, so it coincides with linear stability.

## Sources

- Ruta Mehta, Ioannis Panageas, Georgios Piliouras, Sadra Yazdanbod, "The Complexity of Genetic Diversity", in *24th Annual European Symposium on Algorithms (ESA 2016)*, LIPIcs 57 (2016), 65:1–65:17, <https://doi.org/10.4230/LIPIcs.ESA.2016.65>; preprint arXiv:1411.6322, <https://doi.org/10.48550/arXiv.1411.6322>. Numbering of arXiv v2: Section 5, Theorem 5.6.
