# Order-sum bound under a normal quotient

Let $G$ be a finite group and let $N\trianglelefteq G$. Then

$$
\psi(G)\leq |N|^2\psi(G/N).
$$

Equivalently, $\sigma(G)\leq\sigma(G/N)$. For each $g\in G$, the order of $g$ is at most $|N|$ times the order of its image in $G/N$; every quotient element has $|N|$ preimages. The endpoints $N=1$ and $N=G$ are included.

This is a **normal quotient** inequality. It does not assert the generally false inequality $\psi(G)\leq [G:H]^2\psi(H)$ for an arbitrary subgroup $H$; a counterexample is given in [Section 3 of Baniasad Azad–Khosravi](https://arxiv.org/abs/1905.00815).

## Expansion

Statement prerequisites:

- [Sum of element orders](sum-of-element-orders.md)
- [Normalization by the square of the group order](square-normalized-sum.md)
- [Normal subgroup](../../group-basics/normal-subgroup.md)
- [Quotient group](../../group-basics/quotient-group.md)

Proof prerequisites:

- [Lagrange's theorem](../../group-basics/lagrange-theorem.md)

## Sources

- M. Baniasad Azad and B. Khosravi, *On two conjectures about the sum of element orders*, [arXiv:1905.00815](https://arxiv.org/abs/1905.00815), Lemma 1.3; M. Tărnăuceanu, *Detecting structural properties of finite groups by the sum of element orders*, [arXiv:1904.03340](https://arxiv.org/abs/1904.03340), equation (1).
