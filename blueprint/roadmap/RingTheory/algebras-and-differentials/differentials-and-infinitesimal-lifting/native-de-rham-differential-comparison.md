# The relative de Rham differential is uniquely determined on generators

Let $R\to B$ be a homomorphism of commutative rings and write $d_{\mathrm{univ}}:B\to\Omega^1_{B/R}$ for the universal derivation. On the graded exterior algebra $\Omega^\bullet_{B/R}=\bigwedge_B^\bullet\Omega^1_{B/R}$ there is exactly one $R$-linear graded derivation $D$ of degree one with $D(b)=d_{\mathrm{univ}}b$ and $D(d_{\mathrm{univ}}b)=0$ for every $b\in B$. It is the ordinary relative de Rham differential.

## Proof sketch

The ordinary differential satisfies both equations and the graded Leibniz rule. For any such $D$, that rule gives $D(b_0\,d_{\mathrm{univ}}b_1\wedge\cdots\wedge d_{\mathrm{univ}}b_q)=d_{\mathrm{univ}}b_0\wedge\cdots\wedge d_{\mathrm{univ}}b_q$. These products span each exterior degree over $R$, including degree zero, so the degreewise maps agree with the ordinary differential.

## Depends on

- [The relative de Rham complex](../../not-yet-classified/complex/de-rham-complex.md)

## Proof depends on

- [Uniqueness of the de Rham differential in each degree](../../not-yet-classified/basic/de-rham-differential-unique.md)
- [The de Rham formula on generators](../../not-yet-classified/de-rham/de-rham-smul-multi.md)

## Sources

- Illusie, “Complexe de de Rham-Witt et cohomologie cristalline,” Annales scientifiques de l’É.N.S. 12 (1979), 501–661 — [journal edition](https://www.numdam.org/item/ASENS_1979_4_12_4_501_0.pdf), § 0, (3.1.1), p. 534: the relative de Rham complex is a strictly anticommutative differential graded algebra.
- The Stacks Project, [Algebra, § The de Rham complex, lines 34387–34450](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/algebra.tex#L34387-L34450), Tags 0FKF and 0FKG: exterior degrees, the generator formula and spanning, and $d(db)=0$.
