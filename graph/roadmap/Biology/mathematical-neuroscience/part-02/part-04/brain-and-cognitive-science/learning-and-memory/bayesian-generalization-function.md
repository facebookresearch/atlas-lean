# Bayesian generalization function under weak and strong sampling

Seeing several examples of a category changes which hypotheses remain plausible. A learner who believes the examples were deliberately sampled from the category draws different conclusions from one who treats them as externally selected tests.

Fix a finite stimulus universe and a finite family of nonempty hypotheses $h$, each a subset, with a prior $p(h)$ summing to one. One hypothesis is the true consequential region $C$. Observe the ordered list $X=(x_1,\ldots,x_n)$ of examples, all labeled positive. In **weak sampling**, locations are selected independently of the true hypothesis; conditional on the locations, the likelihood of the labels is $L_h=1$ if $X$ is contained in $h$ (every example belongs to $h$), and zero otherwise. This indicator is not a normalized distribution over locations. In **strong sampling**, locations are independent uniform draws with replacement from $h$. Their joint likelihood is $L_h=|h|^{-n}$ when every example belongs to $h$, and zero otherwise.

If the evidence $Z=\sum_h p(h)L_h$ is positive, the posterior is $p(h\mid X)=p(h)L_h/Z$, and the probability of generalization to an object $y$ is

$$
P(y\in C\mid X)=\sum_{h:\,y\in h}p(h\mid X).
$$

## Worked example

Let $\mathcal{H} = \{h_1, h_2\}$ with $h_1 = \{1, 2\}$, $h_2 = \{1, 2, 3, 4\}$, equal priors, and one example $X=(1)$.

- Weak sampling: both likelihoods are $1$, so $p(h_1 \mid X) = p(h_2 \mid X) = 1/2$ and $p(3 \in C \mid X) = 1/2$.
- Strong sampling: the likelihoods are $1/2$ and $1/4$, so $p(h_1 \mid X) = 2/3$, $p(h_2 \mid X) = 1/3$, and $p(3 \in C \mid X) = 1/3$.

The difference grows with repeated compatible evidence according to the [size-principle likelihood ratio](size-principle-likelihood-ratio.md).

## Depends on

None.

## Proof depends on

None.

## Sources

- J. B. Tenenbaum and T. L. Griffiths, "Generalization, similarity, and Bayesian inference", *Behavioral and Brain Sciences* 24(4) (2001), 629–640. Section 2.1: hypothesis space of consequential regions, exactly one true. Section 2.2: hypothesis averaging, Eq. (1), and the remark that sums become integrals over a continuum. Section 2.3: Bayes' rule, Eqs. (2)–(3); weak sampling, Eq. (4); strong sampling with $\lvert h \rvert$ the cardinality or measure, Eq. (5). Section 3.2: independent examples, Eq. (6), and the multi-example strong-sampling likelihood, Eq. (7). The worked example is an illustration computed from these equations.

- [Source text or publication record](https://pubmed.ncbi.nlm.nih.gov/12048947/).
