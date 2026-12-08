# Ozawa's sum-of-squares characterization of property (T)

A finitely generated group has Kazhdan's property (T) if and only if, for some $\lambda > 0$, the square of its group-ring Laplacian minus $\lambda$ times the Laplacian is a sum of hermitian squares in the real group ring.

**Theorem (Ozawa).** Let $G$ be a finitely generated discrete group with finite symmetric generating set $S$, and let $\Delta_S = |S| - \sum_{s \in S} s \in \mathbb{R}[G]$. Then $G$ has Kazhdan's property (T) if and only if there exist $\lambda > 0$ and $\xi_1, \dots, \xi_k \in \mathbb{R}[G]$ such that

$$
\Delta_S^2 - \lambda \Delta_S = \sum_{i=1}^{k} \xi_i^* \xi_i \quad \text{in } \mathbb{R}[G].
$$

**Proof idea.** Property (T) is a spectral gap for $\Delta_S$ in the maximal group $C^*$-algebra; Ozawa's noncommutative Positivstellensatz turns this gap into the algebraic identity.

## Expansion

Statement prerequisites:

- [Property (T)](../../property-t-for-automorphism-groups-of-free-group/property-t.md)
- [Finitely generated group](../../../presentations-and-decision-problems/finite-generation-and-presentation/generators-and-relations/finitely-generated-group.md)

Proof prerequisites:

- [Property (T)](../../property-t-for-automorphism-groups-of-free-group/property-t.md)

## Sources

- Narutaka Ozawa, *Noncommutative real algebraic geometry of Kazhdan's property (T)*, Journal of the Institute of Mathematics of Jussieu 15 (2016), 85–90, [DOI 10.1017/S1474748014000309](https://doi.org/10.1017/S1474748014000309), Main Theorem.
