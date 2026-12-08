# Beurling density in phase space

The lower and upper Beurling densities $D^-(\Gamma)$ and $D^+(\Gamma)$ measure the asymptotic minimum and maximum concentration of points of a discrete subset $\Gamma \subset \mathbb{C}$ (identified with $\mathbb{R}^2$) per unit phase-space area, governing sampling and interpolation thresholds in Bargmann–Fock space.

A discrete subset $\Gamma \subset \mathbb{C}$ is **uniformly separated** (or **separated**) if

$$
\delta(\Gamma) = \inf_{\substack{\gamma, \gamma' \in \Gamma \\ \gamma \ne \gamma'}} |\gamma - \gamma'| > 0.
$$

For $r > 0$ and $z \in \mathbb{C}$, let $Q_r(z) = z + [-r/2, r/2) + i[-r/2, r/2)$ denote the half-open axis-aligned square of side length $r$ and area $r^2$ centered at $z$, and write $n^-(r) = \inf_{z \in \mathbb{C}} \#(\Gamma \cap Q_r(z))$ and $n^+(r) = \sup_{z \in \mathbb{C}} \#(\Gamma \cap Q_r(z))$. The **lower and upper Beurling densities** of $\Gamma$ are

$$
D^-(\Gamma) = \liminf_{r \to \infty} \frac{n^-(r)}{r^2}, \qquad D^+(\Gamma) = \limsup_{r \to \infty} \frac{n^+(r)}{r^2}.
$$

Equivalently, squares $Q_r(z)$ may be replaced by Euclidean disks $B(z, R)$ divided by $\pi R^2$. For any full-rank lattice $\Lambda = A \mathbb{Z}^2 \subset \mathbb{R}^2 \cong \mathbb{C}$ of covolume $|\Lambda| = |\det A| > 0$, $\Lambda$ is uniformly separated and satisfies $D^-(\Lambda) = D^+(\Lambda) = |\Lambda|^{-1}$; in particular, for $\Lambda = a \mathbb{Z} \times b \mathbb{Z}$ ($a, b > 0$), $D^-(\Lambda) = D^+(\Lambda) = (ab)^{-1}$.

## Depends on

- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)

## Proof depends on

- [Segal–Bargmann–Fock space](../time-frequency-representations/segal-bargmann-fock-space.md)

## Sources

- K. Seip, *Density theorems for sampling and interpolation in the Bargmann–Fock space I*, J. Reine Angew. Math. 429 (1992), 91–106, §1, [doi:10.1515/crll.1992.429.91](https://doi.org/10.1515/crll.1992.429.91).
- K. Gröchenig, *Foundations of Time-Frequency Analysis*, Birkhäuser Boston, 2001, Chapter 7, §7.5, [doi:10.1007/978-1-4612-0003-1](https://doi.org/10.1007/978-1-4612-0003-1).
