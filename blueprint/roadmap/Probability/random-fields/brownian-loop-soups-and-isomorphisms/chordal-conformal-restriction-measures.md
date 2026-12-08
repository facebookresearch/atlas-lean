# Lawler–Schramm–Werner classification of chordal conformal restriction measures

Two-sided chordal conformal restriction measures in the upper half-plane $\mathbb{H}$ form a unique one-parameter family indexed by $\alpha \ge 5/8$, constructed by taking the filled union of chordal $\mathrm{SLE}_\kappa$ ($\kappa = 6/(2\alpha + 1)$) with all intersecting loops from an independent Brownian loop soup.

Let $\mathcal{A}$ be the collection of compact $\mathbb{H}$-hulls $A = \overline{A \cap \mathbb{H}}$ bounded away from $0$ ($0 \notin A$), and for each $A \in \mathcal{A}$ let $\Phi_A : \mathbb{H} \setminus A \to \mathbb{H}$ be the unique conformal bijection with $\Phi_A(0) = 0$, $\Phi_A(\infty) = \infty$, and $\lim_{z \to \infty} \Phi_A(z)/z = 1$. A probability law $\mathbb{P}$ on closed simply connected unbounded subsets $K \subset \overline{\mathbb{H}}$ with $K \cap \mathbb{R} = \{0\}$ satisfies **two-sided chordal conformal restriction** if for every $A \in \mathcal{A}$ we have $\mathbb{P}(K \cap A = \emptyset) > 0$ and the conditional law of $\Phi_A(K)$ given $\{K \cap A = \emptyset\}$ equals $\mathbb{P}$.

1. **Classification and threshold $\alpha \ge 5/8$:** A law $\mathbb{P}$ satisfies two-sided chordal conformal restriction if and only if there exists a unique exponent $\alpha \ge 5/8$ such that

$$
\mathbb{P}(K \cap A = \emptyset) = \Phi_A'(0)^\alpha \qquad \text{for all } A \in \mathcal{A}.
$$

No such probability measure exists for $\alpha < 5/8$, and for each $\alpha \ge 5/8$ the law $\mathbb{P}_\alpha$ is unique.

2. **Loop-soup realization:** At $\alpha = 5/8$, $\mathbb{P}_{5/8}$ is the law of chordal $\mathrm{SLE}_{8/3}$. More generally, for every $\alpha \ge 5/8$, set $\kappa := \frac{6}{2\alpha + 1} \in (0, 8/3]$ (whose $\mathrm{SLE}_\kappa$ central charge is $c(\kappa) = \frac{(3\kappa - 8)(6 - \kappa)}{2\kappa} \le 0$) and define the nonnegative loop-soup intensity parameter

$$
\lambda(\alpha) := -\frac{c(\kappa)}{2} = \frac{(8 - 3\kappa)(6 - \kappa)}{4\kappa} = \frac{\alpha(8\alpha - 5)}{2\alpha + 1} \ge 0.
$$

Then $\mathbb{P}_\alpha$ is realized as the filled union (complement of the unbounded connected components of $\mathbb{H}$ minus the union) of an independent chordal $\mathrm{SLE}_\kappa$ curve $\gamma$ and all individual loops intersecting $\gamma$ from an independent Brownian loop soup $\mathcal{L}_{\mathbb{H}}^{\lambda(\alpha)}$ of intensity $\lambda(\alpha)\,\mu_{\mathbb{H}}^{\mathrm{loop}}$. In particular, $\alpha = 1$ ($\kappa = 2$, $\lambda = 1$, corresponding to $-c(2) = 2$) gives the hull of a Brownian excursion from $0$ to $\infty$ in $\mathbb{H}$, and for any $\alpha_1, \alpha_2 \ge 5/8$ the filled union of independent samples from $\mathbb{P}_{\alpha_1}$ and $\mathbb{P}_{\alpha_2}$ has law $\mathbb{P}_{\alpha_1 + \alpha_2}$.

## Depends on

- [Brownian loop measure and Brownian loop soup](brownian-loop-measure-and-loop-soup.md)
- [Conformal invariance and restriction property of the Brownian loop measure](conformal-invariance-and-restriction-of-brownian-loop-measure.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](../../percolation/schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)
- [Restriction property of $\mathrm{SLE}_{8/3}$](../../percolation/schramm-loewner-evolution/sle-restriction-property.md)

## Proof depends on

- [Brownian loop measure and Brownian loop soup](brownian-loop-measure-and-loop-soup.md)
- [Conformal invariance and restriction property of the Brownian loop measure](conformal-invariance-and-restriction-of-brownian-loop-measure.md)
- [Schramm's characterization of chordal $\mathrm{SLE}_\kappa$](../../percolation/schramm-loewner-evolution/schramm-conformal-invariance-domain-markov-characterization.md)
- [Restriction property of $\mathrm{SLE}_{8/3}$](../../percolation/schramm-loewner-evolution/sle-restriction-property.md)

## Sources

- G. F. Lawler, O. Schramm, and W. Werner, *Conformal restriction: the chordal case*, J. Amer. Math. Soc. 16 (2003), 917–955, [AMS](https://doi.org/10.1090/S0894-0347-03-00430-2), Theorem 3.1 and Section 5.
- G. F. Lawler and W. Werner, *The Brownian loop soup*, Probab. Theory Related Fields 128 (2004), 565–588, [Springer](https://doi.org/10.1007/s00440-003-0319-6), Theorem 1 and Section 5.
- T. Lupu, *Convergence of the two-dimensional random walk loop-soup clusters to CLE*, J. Eur. Math. Soc. (JEMS) 21 (2019), 1201–1227, [EMS Press](https://doi.org/10.4171/JEMS/859), Section 1.
