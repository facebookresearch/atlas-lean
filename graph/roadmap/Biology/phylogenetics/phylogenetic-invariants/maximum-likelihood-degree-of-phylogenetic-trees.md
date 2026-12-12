# Maximum likelihood degree of phylogenetic tree models

For generic data, the number of complex solutions of the likelihood equations of a phylogenetic model, divided by the generic fiber size, is finite and holds constant: the maximum likelihood (ML) degree. García Puente, Garrote-López and Shehu pose determining the ML degrees of group-based models left open by their computations on trees with at most five leaves, and those of larger trees and more general models.

**Varieties.** Let $T$ be a phylogenetic tree with $n$ leaves and $M$ one of the group-based substitution models CFN, JC69, K80 or K81. The model gives a polynomial parametrization $\varphi_T^M:\mathbb{C}^d\to\mathbb{C}^{\kappa^n}$ of the leaf-pattern probabilities ($\kappa=2$ for CFN, $\kappa=4$ otherwise), and $V_T^M$ is the Zariski closure of its image, the phylogenetic variety.

**ML degree.** For data $u\in\mathbb{Z}_{\ge 0}^{\kappa^n}$ (event counts) let $\ell_u(\theta)=\sum_x u_x\log p_x$ with $p=\varphi_T^M(\theta)$. The ML degree of $(T,M)$ is the number of complex solutions $\theta\in\mathbb{C}^d$ of the critical equations $\partial\ell_u/\partial\theta_1=\cdots=\partial\ell_u/\partial\theta_d=0$, for generic data $u$, divided by the cardinality $\delta_T^M$ of the generic fibers of $\varphi_T^M$ (the source's Definition 3.1).

**Question.** Determine the ML degree of $V_T^M$ for the pairs left open in the source's Tables 1 to 3 (the K81 model on the binary 3-leaf tree, the K80 model on the 4-leaf star tree, and the JC69 model on the 5-leaf star, unresolved and binary trees), and for trees with more leaves and more general models.

## What would settle it

The exact ML degree of each missing pair, with a certified computation or proof; and, for larger trees, formulas or algorithms giving the ML degree of $V_T^M$ as a function of $T$ and $M$, for instance for all binary trees under the CFN model.

## Status

Status (as of 2026-12-12): Open problem as posed by García Puente, Garrote-López and Shehu (2023, Section 5 "Discussion"). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source states: "These missing degrees, along with the degrees of larger trees and more general models, remain an open question and the next step in our studies." Its Tables 1 to 3 report ML degrees computed by homotopy continuation and monodromy for the remaining pairs, for example $1$, $23$ and $1964$ for the CFN, JC69 and K80 models on the binary 3-leaf tree, and $14$ and $668$ for the CFN model on the binary 4-leaf and 5-leaf trees. Hoşten, Khetan and Sturmfels give the algebraic framework for solving the likelihood equations, and Catanese, Hoşten, Khetan and Sturmfels develop the general theory of the ML degree. The ML degree of Brownian motion tree models, a Gaussian analogue, is recorded on [its own page](../substitution-models/models-alignment-and-identifiability/ml-degree-of-brownian-motion-tree-models/ml-degree-of-brownian-motion-tree-models-on-star-trees.md).

## Depends on

- [Hadamard conjugation for group-based models](hadamard-conjugation-for-group-based-models.md)

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: the source asks for a list of unknown integers and for an open-ended family of larger cases, not one proposition. Planned pages: (1) the group-based models CFN, JC69, K80 and K81 on a tree through their Fourier (Hadamard) parametrization, and the variety $V_T^M$; (2) the log-likelihood $\ell_u$ for nonnegative integer data and the ML degree as the generic number of complex solutions of the critical equations divided by the generic fiber size; (3) one value proposition "the ML degree of $(T,M)$ equals $N$" for each missing pair of the source's Tables 1 to 3, once a candidate value is computed; (4) for larger trees, a proposition giving the ML degree as an explicit function of $(T,M)$ for a named family of trees.

## Sources

- L. D. García Puente, M. Garrote-López, E. Shehu, "Computing algebraic degrees of phylogenetic varieties", *Algebraic Statistics* 14(2) (2023), 215–231. <https://doi.org/10.2140/astat.2023.14.215>; Definition 3.1, Tables 1 to 3 and Section 5 of arXiv:2210.02116v2. <https://arxiv.org/abs/2210.02116v2>
- S. Hoşten, A. Khetan, B. Sturmfels, "Solving the likelihood equations", *Foundations of Computational Mathematics* 5(4) (2005), 389–407. <https://doi.org/10.1007/s10208-004-0156-8>
- F. Catanese, S. Hoşten, A. Khetan, B. Sturmfels, "The maximum likelihood degree", *American Journal of Mathematics* 128(3) (2006), 671–697. <https://doi.org/10.1353/ajm.2006.0019>
