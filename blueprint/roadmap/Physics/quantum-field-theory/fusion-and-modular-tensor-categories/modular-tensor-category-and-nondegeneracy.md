# Non-degenerate braiding and modular tensor categories

A ribbon fusion category $\mathcal{B}$ over $\mathbb{C}$ is modular if and only if its $S$-matrix is invertible, if and only if its Müger center is trivial; in this case $S$ and $T$ generate a projective representation of $\mathrm{SL}(2, \mathbb{Z})$.

Let $\mathcal{B}$ be a [ribbon fusion category](ribbon-categories-and-topological-twists.md) over $\mathbb{C}$ with normalized [$S$-matrix](modular-s-and-t-matrices.md), $T$-matrix, charge conjugation matrix $C$, total quantum dimension $\mathcal{D} = \sqrt{\dim(\mathcal{B})} > 0$, and Gauss sums $\tau_\pm$. The **Müger center** (symmetric center) $\mathcal{Z}_2(\mathcal{B})$ is the full fusion subcategory of objects $X \in \mathcal{B}$ transparent to every object $Y \in \mathcal{B}$, meaning $c_{Y,X} \circ c_{X,Y} = \mathrm{id}_{X \otimes Y}$ for all $Y \in \mathcal{B}$.

**Theorem (Equivalence of modularity conditions and $\mathrm{SL}(2, \mathbb{Z})$ relations).** The following conditions on $\mathcal{B}$ are equivalent:

1. $\mathcal{B}$ is **non-degenerate**: $\mathcal{Z}_2(\mathcal{B}) = \langle \mathbf{1} \rangle \simeq \mathrm{Vec}_{\mathbb{C}}$.
2. The [$S$-matrix](modular-s-and-t-matrices.md) is invertible ($\det S \ne 0$).
3. The canonical braided functor $\mathcal{B} \boxtimes \mathcal{B}^{\mathrm{rev}} \to \mathcal{Z}(\mathcal{B})$ into the Drinfeld center is a braided equivalence.

A ribbon fusion category satisfying these equivalent conditions is a **modular tensor category** (MTC). In any modular tensor category over $\mathbb{C}$, the Gauss sums satisfy $\tau_+ \tau_- = \dim(\mathcal{B}) = \mathcal{D}^2$ (hence $|\tau_+| = \mathcal{D} > 0$ in the unitary case), and the matrices $S, T, C$ obey the modular relations

$$
S^2 = C, \qquad C^2 = I, \qquad (ST^{-1})^3 = \frac{\tau_-}{\mathcal{D}} S^2 = \frac{\tau_-}{\mathcal{D}} C, \qquad CT = TC, \qquad CS = SC.
$$

In particular, $\mathcal{S} = S$ and $\mathcal{T} = (\tau_- / \mathcal{D})^{-1/3} T^{-1}$ define a linear representation of $\mathrm{SL}(2, \mathbb{Z})$ (and $S, T$ define a projective representation of $\mathrm{SL}(2, \mathbb{Z})$). When $\mathcal{B}$ is unitary, $S$ is both symmetric and unitary ($S^T = S$ and $S^\dagger S = I$).

## Depends on

- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)
- [Modular S- and T-matrices and Gauss sums](modular-s-and-t-matrices.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)

## Proof depends on

- [Ribbon fusion categories and topological twists](ribbon-categories-and-topological-twists.md)
- [Modular S- and T-matrices and Gauss sums](modular-s-and-t-matrices.md)
- [Quantum dimensions and global categorical dimension](quantum-dimension-and-global-dimension.md)

## Sources

- [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor Categories*, Mathematical Surveys and Monographs 205, AMS (2015), Propositions 8.13.8 and 8.20.12, and Theorem 8.16.1](https://doi.org/10.1090/surv/205)
- [B. Bakalov, A. Kirillov Jr., *Lectures on Tensor Categories and Modular Functors*, University Lecture Series 21, AMS (2001), Theorem 3.1.7 and Theorem 3.1.19](https://doi.org/10.1090/ulect/021)
- [M. Müger, *From subfactors to categories and topology II: The quantum double of tensor categories and subfactors*, J. Pure Appl. Algebra 180 (2003), 159–219, Section 2](https://doi.org/10.1016/s0022-4049(02)00248-7)
