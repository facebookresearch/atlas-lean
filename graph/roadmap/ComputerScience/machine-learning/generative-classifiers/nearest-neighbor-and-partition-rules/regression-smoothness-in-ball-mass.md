# Regression smoothness in the mass of a ball

Let $\mu$ and $\eta$ be the feature distribution and regression function in the metric binary setting of nearest neighbor voting. Write $B(x,r)$ for the closed ball $\{u:\rho(x,u)\le r\}$ and $B^\circ(x,r)$ for the open ball $\{u:\rho(x,u)<r\}$. The support $S$ consists of those $x$ with $\mu(B(x,r))>0$ for every $r>0$. For a measurable set $A$ of positive mass, write

$$
\eta(A)=\frac{1}{\mu(A)}\int_A\eta\,d\mu.
$$

For $\alpha,L>0$, call $\eta$ **$(\alpha,L)$-smooth** if every $x\in S$ and every $r>0$ satisfy

$$
\left|\eta(B(x,r))-\eta(x)\right|\le L\,\mu(B^\circ(x,r))^\alpha.
$$

The average on the left uses the closed ball. Only the mass of the open ball enters on the right.

## Depends on

- [Nearest neighbor voting, Bayes disagreement and risk](nearest-neighbor-vote-and-risk.md)
- [Open ball in a pseudometric space](../../../../Topology/metric-spaces/metric-open-ball.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

None.

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §2, p. 4, and §§2.2 and 2.2.1, p. 5, including (3); [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §C.3, (5), p. 15.
