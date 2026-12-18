# Bieberbach First Theorem on Crystallographic Groups

Every crystallographic group in $n$ dimensions contains its pure translations as a normal lattice of rank $n$ and finite index, so every space group is an extension of a lattice by a finite point group.

Let $\mathrm{Isom}(\mathbb{R}^n)=\mathbb{R}^n\rtimes O(n)$ act by $x\mapsto Ax+b$ with $A\in O(n)$ and $b\in\mathbb{R}^n$, where $n\geq 1$. A subgroup $G\leq\mathrm{Isom}(\mathbb{R}^n)$ is crystallographic if it is discrete in the natural topology of $\mathrm{Isom}(\mathbb{R}^n)$ and the orbit space $\mathbb{R}^n/G$ is compact. Let $r\colon G\to O(n)$ send $x\mapsto Ax+b$ to its linear part $A$, and let $T=\ker r=G\cap\mathbb{R}^n$ be the subgroup of pure translations.

**Theorem.** For every crystallographic group $G\leq\mathrm{Isom}(\mathbb{R}^n)$:

1. $T$ is a normal subgroup of $G$ and is a lattice, that is, $T=\mathbb{Z}v_1\oplus\cdots\oplus\mathbb{Z}v_n$ for some basis $v_1,\dots,v_n$ of $\mathbb{R}^n$; in particular $T\cong\mathbb{Z}^n$ is free abelian of rank exactly $n$.
2. The index $[G:T]$ is finite, and $r$ induces an injective homomorphism $G/T\hookrightarrow O(n)$ whose image $P=r(G)$ is a finite group (the point group).
3. Every element of $P$ maps the lattice $T$ onto itself, so $G$ is an extension $1\to T\to G\to P\to 1$ of the lattice $T\cong\mathbb{Z}^n$ by the finite group $P$.

## Context

This theorem answers the first half of Hilbert's eighteenth problem and is the foundation of mathematical crystallography: it guarantees that every space group has a translation lattice and a finite point group, which is what makes the finite classifications of crystal classes, lattice types and space groups possible.

## Depends on

None.

## Proof depends on

None.

## Expansion

Normality and injectivity of $G/T\to O(n)$ are immediate since $T$ is the kernel of the homomorphism $r$. The substantive step is showing that $T$ spans $\mathbb{R}^n$ and is discrete: one proves a commutator estimate showing that elements of $G$ whose linear parts are close to the identity and whose translation parts are small generate translations (a Zassenhaus-type neighborhood argument), then uses cocompactness to show these translations span $\mathbb{R}^n$. Discreteness of $G$ then forces $T$ to be a discrete subgroup of $\mathbb{R}^n$ of full rank, hence a lattice. Finiteness of $P$ follows because $P$ preserves the lattice $T$, so it embeds into $GL(n,\mathbb{Z})\cap O(n)$ in a lattice basis, which is a discrete subgroup of the compact group $O(n)$ and hence finite. Prerequisites include the topology of $\mathrm{Isom}(\mathbb{R}^n)$, discrete subgroups of $\mathbb{R}^n$ as lattices, and the Zassenhaus commutator lemma.

## Sources

- [L. Bieberbach, Ueber die Bewegungsgruppen der Euklidischen Raeume I, Mathematische Annalen 70 (1911) 297-336](https://doi.org/10.1007/BF01564500)
