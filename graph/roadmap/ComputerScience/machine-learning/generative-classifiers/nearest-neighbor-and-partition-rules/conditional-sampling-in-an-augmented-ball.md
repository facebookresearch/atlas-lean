# Conditional sampling inside an augmented nearest neighbor ball

In the nearest neighbor setting, attach independent uniform marks $Z_i\in[0,1]$ to the $n$ training observations, independently of all features and labels. Use the same marks for every query: a single ordering by increasing mark resolves all distance ties. Write $P=\mu\times\nu$ for the law of $(X_i,Z_i)$, where $\nu$ is Lebesgue measure on $[0,1]$.

Fix a query $x\in\mathcal X$ and integers $1\le k<n$. In increasing lexicographic order of $(\rho(x,X_i),Z_i)$ let $(U,V)$ be the augmented feature at rank $k+1$. Set $r=\rho(x,U)$ and

$$
A=\{(u,z)\in\mathcal X\times[0,1]:\rho(x,u)<r\text{ or }(\rho(x,u)=r\text{ and }z<V)\}.
$$

For almost every value of $(U,V)$, $P(A)>0$. Given such a pair, the $k$ preceding augmented features, listed in sample-index order rather than distance order, are independent with common law

$$
E\longmapsto\frac{P(E\cap A)}{P(A)}
$$

on measurable sets $E$. Their labels in this listing are conditionally independent Bernoulli variables with common success probability $\eta'(A)$, the regression average on $A$. The restriction is used only for $P(A)>0$; at $r=0$ this is the average on $\{x\}\times[0,V)$, not an average on an empty open ball.

## Depends on

- [Nearest neighbor voting, Bayes disagreement and risk](nearest-neighbor-vote-and-risk.md)
- [Regression averages on augmented nearest neighbor balls](augmented-nearest-neighbor-ball-average.md)
- [Independent random variables](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)
- [Lebesgue measure on the unit interval](../../../../MeasureTheory/lp-spaces/reverse-h-lder-inequality/icc01.md)
- [Product measure by vertical sections](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/product-measure-vertical.md)
- [Binary Label Kernel](../../pac-learning/1-nearest-neighbor-classification/binary-label-kernel.md)
- [Bernoulli distribution $\mathrm{Ber}(x, y, p)$](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/bernoulli-and-two-point-distributions/bernoulli-measure.md)

## Proof depends on

- The sampling representation in the proof of Lemma 9: given the augmented feature of rank $k+1$, the inside and outside draws are independently sampled from their respective normalized restrictions, with no outside draw when $k=n-1$, followed by a uniform permutation and conditional labeling.

## Sources

- K. Chaudhuri and S. Dasgupta, [*Rates of convergence for nearest neighbor classification*](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Paper.pdf), Advances in Neural Information Processing Systems 27 (2014), §2, p. 4; [proceedings supplement](https://proceedings.neurips.cc/paper_files/paper/2014/file/2b764b803acec2d590f02b160f8a3700-Supplemental.zip), `nips-full.pdf`, §A.1, p. 10, and §A.2, proof of Lemma 9, steps 1 to 5 and the following paragraph, p. 11.
