# The Riemann form of an invertible sheaf on a complex abelian variety

Let $A$ be a complex abelian variety, with tangent space $T_A$ at the origin and lattice of periods
$\Gamma_A$ ([the exponential and the lattice of periods](exponential-and-lattice-of-periods.md)). By
the Appell–Humbert theorem, the Picard group $\operatorname{Pic}(A)$ is identified with the group of
pairs $(H, \chi)$ where

- $H$ is a hermitian form on $T_A$, linear in its second argument, with $\operatorname{Im}
  H(\Gamma_A, \Gamma_A) \subset \mathbb{Z}$;
- $\chi \colon \Gamma_A \to \{z \in \mathbb{C} \mid \lvert z \rvert = 1\}$ is a map with
  $\chi(\gamma_1 + \gamma_2)\, \chi(\gamma_1)^{-1} \chi(\gamma_2)^{-1} = \exp\bigl(i \pi
  \operatorname{Im} H(\gamma_1, \gamma_2)\bigr)$ for all $\gamma_1, \gamma_2 \in \Gamma_A$.

When $(H, \chi)$ corresponds to $L \in \operatorname{Pic}(A)$, it is the **Appell–Humbert datum** of
$L$, and its first component $H = H_L$ is the **Riemann form** of $L$. It depends only on the image
of $L$ in the Néron–Severi group $\operatorname{NS}(A)$.

A [polarization](../../rigidity-line-bundles-and-duality/polarization.md) $\lambda \colon A \to A^\vee$, with $A^\vee$ the
[dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), induces a Riemann form $H_\lambda$ on $T_A$, a
hermitian form with $\operatorname{Im} H_\lambda(\gamma, \delta) \in \mathbb{Z}$ for all $\gamma,
\delta \in \Gamma_A$: the Riemann form of an ample invertible sheaf defining $\lambda$.

Gaudron and Rémond (arXiv:1105.1230v1, §2.4, p. 7) state the Appell–Humbert theorem without proof,
and refer to D. Mumford, *Abelian varieties*, p. 20, and to C. Birkenhake and H. Lange, *Complex
abelian varieties*, p. 32, neither of which was read.

## Depends on

- [The exponential and the lattice of periods of a complex abelian variety](exponential-and-lattice-of-periods.md),
  for $T_A$ and $\Gamma_A$
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for polarizations
- [Dual abelian variety](../../rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $A^\vee$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, read in the
  version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>: §2.4, p. 7 (the
  Appell–Humbert datum, the Riemann form and its dependence on the class in $\operatorname{NS}(A)$
  only, and the Riemann form of an ample sheaf defining a polarization). The published version,
  Comment. Math. Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>, was not read.
- P. Autissier, *Un lemme matriciel effectif*, read in the version arXiv:1104.5644 (version 1),
  <https://arxiv.org/abs/1104.5644v1>: §3.1, Définition, p. 4 (the Riemann form $H_L$ that a
  polarization $L \colon A \to A^\vee$ induces on $T_A$). The published version, Math. Z. 273
  (2013), 355–361, <https://doi.org/10.1007/s00209-012-1008-x>, was not read.
