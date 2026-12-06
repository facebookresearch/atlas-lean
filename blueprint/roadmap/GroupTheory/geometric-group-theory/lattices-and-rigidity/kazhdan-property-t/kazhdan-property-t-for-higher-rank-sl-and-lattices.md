# Kazhdan's property (T) for SL_n(R), SL_n(Z), and higher-rank lattices

For every integer $n \ge 3$, the Lie group $\mathrm{SL}_n(\mathbb{R})$ and its lattice $\mathrm{SL}_n(\mathbb{Z})$ have Kazhdan's property (T), and more generally every connected simple Lie group of real rank at least $2$ (and every lattice in it) has property (T), whereas $\mathrm{SL}_2(\mathbb{R})$ and $\mathrm{SL}_2(\mathbb{Z})$ fail property (T).

**Theorem (Kazhdan, 1967; Bekka–de la Harpe–Valette, Theorems 1.4.15, 1.6.1, 1.7.1, and 3.5.4).**

1. For every integer $n \ge 3$, $\mathrm{SL}_n(\mathbb{R})$ has Kazhdan's property (T).
2. More generally, every connected simple Lie group $G$ of real rank $\operatorname{rank}_{\mathbb{R}}(G) \ge 2$ (as well as the rank-$1$ groups $\mathrm{Sp}(n, 1)$ for $n \ge 2$ and $F_{4(-20)}$) has Kazhdan's property (T).
3. Every lattice $\Gamma \le G$ in a locally compact group $G$ with property (T) has property (T); in particular, $\mathrm{SL}_n(\mathbb{Z})$ has property (T) (hence is finitely generated with finite abelianization and Serre's property (FA)) for every $n \ge 3$.
4. **Sharpness of $n \ge 3$:** $\mathrm{SL}_2(\mathbb{Z})$ is virtually free (contains a finite-index subgroup isomorphic to $F_2$, which surjects onto $\mathbb{Z}$), so neither $\mathrm{SL}_2(\mathbb{Z})$ nor (by item (3)) $\mathrm{SL}_2(\mathbb{R})$ has Kazhdan's property (T).

**Proof outline for $\mathrm{SL}_3(\mathbb{R})$.** Embed $H = \mathrm{SL}_2(\mathbb{R}) \ltimes \mathbb{R}^2$ into $\mathrm{SL}_3(\mathbb{R})$ as block upper-triangular matrices with top-left $\mathrm{SL}_2(\mathbb{R})$ block and top-right column $\mathbb{R}^2$. Let $(\pi, \mathcal{H})$ be a unitary representation of $\mathrm{SL}_3(\mathbb{R})$ that almost has invariant vectors. By relative property (T) of $(H, \mathbb{R}^2)$, there exists a nonzero vector $\xi_0 \in \mathcal{H}$ fixed by the unipotent column subgroup $\mathbb{R}^2$. By the **Mautner phenomenon** (applied to diagonal flows contracting root subgroups in $\mathrm{SL}_3(\mathbb{R})$), any vector fixed by the column subgroup $\mathbb{R}^2$ is also fixed by the opposite unipotent subgroups and hence by all elementary matrices, which generate $\mathrm{SL}_3(\mathbb{R})$; thus $\xi_0 \in \mathcal{H}^{\mathrm{SL}_3(\mathbb{R})} \setminus \{0\}$. More generally, every connected simple Lie group of real rank $\ge 2$ contains a closed subgroup locally isomorphic to $\mathrm{SL}_3(\mathbb{R})$ or $\mathrm{Sp}_4(\mathbb{R})$ (whose proof is analogous via the Heisenberg-type subgroup), and Howe–Moore / Mautner extends invariance to all of $G$. Item (3) then follows from finite-covolume permanence.

## Depends on

- [Relative property (T) for the pair (SL_2(R) semidirect R^2, R^2)](relative-property-t-sl2-semidirect-r2.md)
- [Finite generation, finite abelianization, and Ozawa's Laplacian characterization of property (T)](property-t-finiteness-abelianization-and-ozawa-equivalence.md)
- [SL_n(Z) is a nonuniform lattice in SL_n(R)](../lie-group-lattices-and-rigidity/sl-n-z-is-a-nonuniform-lattice.md)

## Proof depends on

- [Relative property (T) for the pair (SL_2(R) semidirect R^2, R^2)](relative-property-t-sl2-semidirect-r2.md)
- [Finite generation, finite abelianization, and Ozawa's Laplacian characterization of property (T)](property-t-finiteness-abelianization-and-ozawa-equivalence.md)
- [SL_n(Z) is a nonuniform lattice in SL_n(R)](../lie-group-lattices-and-rigidity/sl-n-z-is-a-nonuniform-lattice.md)

## Sources

- D. A. Kazhdan, *Connection of the dual space of a group with the structure of its closed subgroups*, Functional Analysis and Its Applications 1 (1967), 63–65, [DOI 10.1007/BF01075866](https://doi.org/10.1007/BF01075866).
- Bachir Bekka, Pierre de la Harpe, and Alain Valette, *Kazhdan's Property (T)*, New Mathematical Monographs 11, Cambridge University Press, 2008, [DOI 10.1017/CBO9780511542749](https://doi.org/10.1017/CBO9780511542749), Chapter 1 (Theorems 1.4.15, 1.6.1, 1.7.1) and Chapter 3 (Theorem 3.5.4).
