# Conservativity of S^1_2(PV) over Cook's theory PV_1

Buss's theory $S^1_2(\mathrm{PV})$ is $\forall \Sigma^b_1(\mathrm{PV})$-conservative over Cook's universal first-order theory $\mathrm{PV}_1$: every $\forall \Sigma^b_1(\mathrm{PV})$-sentence provable in $S^1_2(\mathrm{PV})$ is already provable in $\mathrm{PV}_1$.

Let $\mathrm{PV}_1$ be the universal first-order theory in the language $\mathcal{L}_{\mathrm{PV}}$ of all Cobham polynomial-time function symbols, axiomatized by the defining equations of $\mathrm{PV}$ together with open (quantifier-free) induction on notation (equivalently, all universal equations provable in Cook's equational theory $\mathrm{PV}$). Let $S^1_2(\mathrm{PV})$ extend $\mathrm{PV}_1$ by the polynomial-induction scheme $\Sigma^b_1(\mathrm{PV})\text{-}\mathrm{PIND}$.

**Theorem (Buss; Krajíček–Pudlák–Takeuti).**

1. For every $\Sigma^b_1(\mathrm{PV})$-formula $\varphi(\bar{x}, y)$, if $S^1_2(\mathrm{PV}) \vdash \forall \bar{x}\, \exists y\, \varphi(\bar{x}, y)$, then there exists a $\mathrm{PV}$ function symbol $f(\bar{x})$ such that $\mathrm{PV}_1 \vdash \forall \bar{x}\, \varphi(\bar{x}, f(\bar{x}))$ (witnessing in $\mathrm{PV}_1$).
2. Consequently, $S^1_2(\mathrm{PV})$ is $\forall \Sigma^b_1(\mathrm{PV})$-conservative (and in particular $\forall \Pi^b_1(\mathrm{PV})$-conservative) over $\mathrm{PV}_1$.
3. Moreover, $S^1_2(\mathrm{PV})$ is a conservative extension of Buss's one-sorted theory $S^1_2$ in $L_2$.

**Proof sketch.** By Buss's witnessing argument (free-cut elimination in the sequent calculus $\mathrm{LKB}$ for $S^1_2(\mathrm{PV})$), every sequent in a proof of $\longrightarrow \exists y\, \varphi(\bar{x}, y)$ with $\varphi \in \Sigma^b_1(\mathrm{PV})$ is witnessed by $\mathrm{PV}$ function symbols whose correctness is proved inside $\mathrm{PV}_1$ using open induction on notation (for $\mathrm{PIND}$ inferences, limited recursion on notation constructs the iterated witness and open induction verifies it). Hence $\mathrm{PV}_1 \vdash \forall \bar{x}\, \varphi(\bar{x}, f(\bar{x}))$, yielding $\forall \Sigma^b_1(\mathrm{PV})$-conservativity.

## Depends on

- [Cook's theory PV of polynomial-time reasoning](../../../../TheoryOfComputation/hierarchy-theorems-and-barriers/meta-complexity-barriers-and-unprovability/bounded-arithmetic-and-witnessing/cooks-theory-pv.md)
- [Buss's bounded arithmetic theories S^i_2 and T^i_2](../bounded-arithmetic-correspondences/buss-theories-s2i-and-t2i.md)
- [Cobham's function-algebra characterization of polynomial time](cobham-characterization-of-fp.md)

## Proof depends on

- [Buss's witnessing theorem](../bounded-arithmetic-correspondences/buss-witnessing-theorem.md)
- [Cobham's function-algebra characterization of polynomial time](cobham-characterization-of-fp.md)
- [Parikh's theorem for bounded arithmetic](parikh-theorem-for-bounded-arithmetic.md)

## Sources

- S. R. Buss, *Bounded Arithmetic*, Bibliopolis, Naples, 1986, [https://mathweb.ucsd.edu/~sbuss/ResearchWeb/bussbook/](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/bussbook/) (Chapter 6: $S^1_2$ and polynomial-time function symbols).
- J. Krajíček, P. Pudlák, and G. Takeuti, "Bounded arithmetic and the polynomial hierarchy", *Annals of Pure and Applied Logic* 52(1–2):143–153, 1991, [doi:10.1016/0168-0072(91)90043-L](https://doi.org/10.1016/0168-0072(91)90043-L) (Section 2: $\mathrm{PV}_1$ and $\forall \Sigma^b_1$-conservativity of $S^1_2(\mathrm{PV})$ over $\mathrm{PV}_1$).
- J. Krajíček, *Bounded Arithmetic, Propositional Logic, and Complexity Theory*, Cambridge University Press, 1995, [doi:10.1017/CBO9780511529948](https://doi.org/10.1017/CBO9780511529948) (Section 7.2, Theorem 7.2.3 and Corollary 7.2.4).
