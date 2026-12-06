# A reducible two-dimensional representation with finite image is a sum of two characters

Let $G$ be a group and $\rho \colon G \to \mathrm{GL}_2(\mathbb{C})$ a homomorphism with finite image. Suppose that
some line of $\mathbb{C}^2$ is stable under every $\rho(g)$. Then there are characters
$\chi_1, \chi_2 \colon G \to \mathbb{C}^\times$ and $P \in \mathrm{GL}_2(\mathbb{C})$ with

$$\rho(g) = P \begin{pmatrix} \chi_1(g) & 0 \\ 0 & \chi_2(g) \end{pmatrix} P^{-1} \qquad \text{for every } g \in G;$$

in particular $\operatorname{Tr} \rho(g) = \chi_1(g) + \chi_2(g)$ and $\det \rho(g) = \chi_1(g)\chi_2(g)$.

Proof. By [Maschke's theorem](../../../../../../RepresentationTheory/finite-group-representations/maschke-decomposition.md),
applied to the finite group $\rho(G)$, the stable line $L_1$ has a stable complement $L_2$. A generator $v_i$ of $L_i$
satisfies $\rho(g) v_i = \chi_i(g) v_i$ for a scalar $\chi_i(g)$, nonzero since $\rho(g)$ is invertible, and
$g \mapsto \chi_i(g)$ is a character. The matrix $P$ with columns $v_1$, $v_2$ is invertible, as $L_1 \cap L_2 = 0$.

## Proof depends on

- [Maschke's theorem](../../../../../../RepresentationTheory/finite-group-representations/maschke-decomposition.md), for the stable complement

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530,
  [doi:10.24033/asens.1277](https://doi.org/10.24033/asens.1277): §8.7, p. 526 ("Si elle ne l'était pas, elle serait
  somme de deux représentations de degré 1"); the proof, through Maschke's theorem, is written out here.
