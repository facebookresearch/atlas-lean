# Regression averages on augmented nearest neighbor balls

Use the binary regression setting of nearest neighbor voting, with no smoothness assumption. Write $\nu$ for Lebesgue measure on $[0,1]$ and $P=\mu\times\nu$. On the product space use the regression function $(u,z)\mapsto\eta(u)$. For $P(A)>0$ write

$$
\eta'(A)=\frac{1}{P(A)}\int_A\eta(u)\,dP(u,z).
$$

Fix $x$ in the support of $\mu$, $r>0$ and a Borel set $I\subseteq[0,1]$. Let $O=B^\circ(x,r)$ and $B=B(x,r)$ be the open and closed balls. The augmented set

$$
A=(O\times[0,1])\cup((B\setminus O)\times I)
$$

has positive mass. With $t=\nu(I)$ its regression average is

$$
\eta'(A)=\frac{t\mu(B)\eta(B)+(1-t)\mu(O)\eta(O)}{t\mu(B)+(1-t)\mu(O)}.
$$

The tie-breaking ball uses $I=[0,z_0)$ for a mark $z_0\in[0,1]$.

## Depends on

- [Nearest neighbor voting, Bayes disagreement and risk](nearest-neighbor-vote-and-risk.md)
- [Regression smoothness in the mass of a ball](regression-smoothness-in-ball-mass.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Borel σ-algebra](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/sigma-algebras/borel.md)
- [Lebesgue measure on the unit interval](../../../../MeasureTheory/lp-spaces/reverse-h-lder-inequality/icc01.md)
- [Product measure by vertical sections](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Outer measure of a Cartesian rectangle](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/rectangle-product-measure.md)
- [Product integral as an iterated integral](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-integral-as-an-iterated-integral.md)

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §2.2, (3), p. 5; [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §A.1, p. 10, and §D, Lemma 25, pp. 18–19.
