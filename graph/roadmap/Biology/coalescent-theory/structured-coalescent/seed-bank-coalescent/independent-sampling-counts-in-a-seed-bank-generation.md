# Independent sampling counts in a seed-bank generation

Consider the [Wright–Fisher model with a geometric seed bank](wright-fisher-model-with-geometric-seed-bank.md), with positive integers $N,M$, an integer $0\le c\le\min(N,M)$, and initial frequencies $(x,y)\in I^N\times I^M$. The germination sample, the parent choices of the $N-c$ active offspring and those of the $c$ new dormant seeds within a generation are assumed to use independent randomness, conditional on the initial configuration. The description of the model explicitly mentions independence between generations; here we specify the joint sampling law within one generation.

In the first generation let $Z$ count the type-$a$ individuals among the $c$ germinating seeds, let $U$ count the type-$a$ individuals among the $N-c$ offspring produced directly into the active population, and let $V$ count the type-$a$ individuals among the $c$ newly produced dormant seeds. Under $\mathbb P_{x,y}$ these three random variables are independent and have distributions

$$
Z\sim\operatorname{Hyp}_{M,c,yM},
\qquad
U\sim\operatorname{Bin}_{N-c,x},
\qquad
V\sim\operatorname{Bin}_{c,x}.
$$

Here $\operatorname{Hyp}_{M,c,yM}$ is the [hypergeometric distribution](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric.md) of the number of type-$a$ individuals in a uniform sample of size $c$ without replacement from $M$ individuals, of whom $yM$ are type $a$. Here $\operatorname{Bin}_{r,p}$ is the [binomial law](../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md) with $r$ trials and success probability $p$.

## Depends on

- [Binomial law as a probability measure](../../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Hypergeometric distribution](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/hypergeometric.md)
- [Wright–Fisher model with a geometric seed bank](wright-fisher-model-with-geometric-seed-bank.md)

## Proof depends on

- The sampling mechanisms in [Wright–Fisher model with a geometric seed bank](wright-fisher-model-with-geometric-seed-bank.md).
- The proof of Proposition 2.2 in Section 2.1 of the source.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, “A new coalescent for seed-bank models”, Ann. Appl. Probab. 26(2) (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, <https://arxiv.org/abs/1411.4747>, Section 2.1, Proposition 2.2.
