# Finite stages of the common-knowledge iteration

Let $M$ be an epistemic model with an enumerated finite set $W$ of worlds, let $G$ be an
enumerated finite set of agents, possibly empty, and let $S \subseteq W$ have decidable
membership. Assume each accessibility relation $R_i$ for $i \in G$ is decidable. Write $w R_G v$
when some $i \in G$ has $w R_i v$.

For a set $X$ of worlds, write $E_G(X) = \{w \in W : \forall v \in W,\ w R_G v \implies v \in X\}$.
The stages, indexed by $k \in \mathbb{N}$, are given by

$$X_0 = S, \qquad X_{k+1} = S \cap E_G(X_k).$$

The step tests the condition by scanning the worlds and the group. The guard $w \in S$ at every
stage requires the starting world itself to belong to $S$, not just its successors.

## Expansion

Statement prerequisites:

- [Epistemic models](../model.md)
- [One accessibility step by a group member](../group-rel.md)

## Sources

- R. Rendsvig, J. Symons and Y. Wang, [*Epistemic Logic*](https://plato.stanford.edu/entries/logic-epistemic/),
  Stanford Encyclopedia of Philosophy, substantive revision 1 December 2023, §3.2, “Notions of
  Group Knowledge” (the union of the group relations, with zero-step reachability).
- J. Bradfield and I. Walukiewicz, [“The mu-calculus and Model Checking”](https://doi.org/10.1007/978-3-319-10575-8_26),
  *Handbook of Model Checking*, Springer, 2018, [author manuscript](https://www.labri.fr/perso/igw/Papers/igw-mu.pdf),
  §2.1, pp. 4–5 (conjunction, the universal modality and greatest-fixed-point approximations).
  For the body $p \land [R_G]X$, interpret $p$ by $S$ and index the approximants from the first
  application to $W$, which yields $S$.
