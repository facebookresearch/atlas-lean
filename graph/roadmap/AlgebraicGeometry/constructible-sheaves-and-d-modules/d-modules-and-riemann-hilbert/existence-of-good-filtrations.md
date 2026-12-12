# Coherence of $\mathcal{D}_X$ and existence of good filtrations

On a smooth complex algebraic variety or complex manifold $X$, the sheaf $\mathcal{D}_X$ is a coherent sheaf of rings with Noetherian stalks, and every coherent left $\mathcal{D}_X$-module admits good filtrations locally (and globally on smooth quasi-projective varieties).

**Theorem (Coherence and good filtrations).** Let $X$ be a smooth complex algebraic variety or complex manifold of dimension $n \ge 1$.

1. **Coherence and Noetherian stalks.** Because $\operatorname{gr}^F \mathcal{D}_X$ (identified with $\pi_* \mathcal{O}_{T^*X}^{\mathrm{pol}}$) is coherent with Noetherian stalks, $\mathcal{D}_X$ is a coherent sheaf of rings with left and right Noetherian stalks.
2. **Characterization and existence of good filtrations.** A compatible filtration $F_\bullet \mathcal{M}$ of a coherent $\mathcal{D}_X$-module $\mathcal{M}$ by coherent $\mathcal{O}_X$-submodules is a good filtration (meaning $\operatorname{gr}^F \mathcal{M}$ is coherent over $\operatorname{gr}^F \mathcal{D}_X$) if and only if locally there exists $k_0 \in \mathbb{Z}$ such that

$$
(F_p \mathcal{D}_X)(F_k \mathcal{M}) = F_{p+k} \mathcal{M} \qquad \text{for all } p \ge 0,\ k \ge k_0.
$$

Every coherent $\mathcal{D}_X$-module admits a good filtration on each affine open subset (in the algebraic setting) or relatively compact open subset (in the analytic setting), and every algebraic coherent $\mathcal{D}_X$-module on a smooth quasi-projective variety admits a global good filtration.

## Depends on

- [Sheaf of linear differential operators $\mathcal{D}_X$ and order filtration](sheaf-of-differential-operators-and-order-filtration.md)
- [Good Filtration](../../not-yet-classified/geometric-dmodule-filtrations/good-filtration.md)

## Proof depends on

- [Sheaf of linear differential operators $\mathcal{D}_X$ and order filtration](sheaf-of-differential-operators-and-order-filtration.md)
- [Good Filtration](../../not-yet-classified/geometric-dmodule-filtrations/good-filtration.md)

## Sources

- Ryoshi Hotta, Kiyoshi Takeuchi, and Toshiyuki Tanisaki, *D-Modules, Perverse Sheaves, and Representation Theory*, Progress in Mathematics 236, Birkhäuser, 2008, Section 2.1 (Theorem 2.1.1 and Corollary 2.1.6), [DOI: 10.1007/978-0-8176-4523-6](https://doi.org/10.1007/978-0-8176-4523-6).
- Masaki Kashiwara, *D-Modules and Microlocal Calculus*, Translations of Mathematical Monographs 217, American Mathematical Society, 2003, Section 2.1, [DOI: 10.1090/mmono/217](https://doi.org/10.1090/mmono/217).
