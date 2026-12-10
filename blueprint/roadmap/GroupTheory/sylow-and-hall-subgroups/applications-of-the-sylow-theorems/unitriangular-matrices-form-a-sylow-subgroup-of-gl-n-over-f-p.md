# Upper unitriangular matrices form a Sylow p-subgroup of GL_n(F_p)

Let $p$ be a prime and $n \ge 1$. The group $\mathrm{GL}_n(\mathbb{F}_p)$ of invertible $n \times n$ matrices over the field $\mathbb{F}_p$ has order $\prod_{i=0}^{n-1} (p^n - p^i)$, whose $p$-part is $p^{n(n-1)/2}$. The subgroup $U$ of upper triangular matrices with every diagonal entry equal to $1$ has order $p^{n(n-1)/2}$, and so $U$ is a Sylow $p$-subgroup of $\mathrm{GL}_n(\mathbb{F}_p)$.

## Expansion

Statement prerequisites:

- [Sylow p-subgroup: a maximal p-subgroup](../sylow-theorems/sylow-subgroup.md), for Sylow $p$-subgroups

Proof prerequisites:

- [Order of the general linear group over a finite field](../../linear-groups/card-general-linear-group-finite-field.md), for $|\mathrm{GL}_n(\mathbb{F}_p)| = \prod_{i=0}^{n-1} (p^n - p^i)$
- [A finite group is a p-group exactly when its order is a power of p](../../finite-p-groups/basic-structure-of-finite-p-groups/a-finite-group-is-a-p-group-exactly-when-its-order-is-a-power-of-p.md), since $|U|$ is a power of $p$
- [Lagrange's theorem: the order of a group is the number of cosets of a subgroup times its order](../../group-basics/lagrange-theorem.md), since no $p$-subgroup of $\mathrm{GL}_n(\mathbb{F}_p)$ has order larger than the $p$-part of the group order, so $U$ is a maximal $p$-subgroup

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Example 5.3, pp. 78–79.
