# Expected number of parent–offspring matches

Consider a closed pool of $N_A\ge2$ adults, containing the two **distinct** parents of each of $n_J\ge1$ sampled juveniles. Draw a uniform sample of $1\le n_A\le N_A$ distinct adults, independently of the juvenile sample and its parentage. Count every matching adult–juvenile pair once; call the total $H$. Then

$$\mathbb E[H\mid\text{juveniles and their parents}]=\frac{2n_A n_J}{N_A}.$$

For a fixed juvenile the number of its parents in the adult sample is the number of [marked items in a uniform sample](../../../Probability/distributions/discrete/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md) with two marked adults. Sum its expectation over juveniles. Siblings may share parents: linearity of expectation does not require the match counts to be independent. Matching the expectation to the observed count gives $2n_A n_J/H$ **only when $H>0$**. Unbiasedness of $H$ for its expected count does not imply unbiasedness of that inverse estimator for census size. No effective-population-size parameter appears in this argument.

## Depends on

- [Marked items in a uniform random sample](../../../Probability/distributions/discrete/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)

## Proof depends on

- [First moment of the hypergeometric distribution](../../../Probability/distributions/discrete/hypergeometric-distribution/sum-mul-hypergeometric-real.md)

## Sources

- M. V. Bravington, H. J. Skaug and E. C. Anderson, “Close-Kin Mark-Recapture,” *Statistical Science* 31 (2016), 259–274, §1 and Figure 1 (the elementary parent–offspring comparison), pp. 259–260, in the text around Figure 1 (no equation number): each juvenile “marks” its two adult parents, an adult sample is one of a juvenile’s two parents with probability $2/N_A$, and $H$ parent–offspring pairs among the $n_J\times n_A$ comparisons give the estimate $\hat N_A=2n_Jn_A/H$. Section 3.1.1, p. 264, requires an adult’s being sampled to be independent of the number of its offspring sampled, given covariates. Section 4.3, pp. 266–267, gives the expected number of kin pairs as $cn^2N^{-1}+o(n^2N^{-1})$, on p. 266, with $c=1/2$ in the setting of Figure 1 with equal numbers of juvenile and adult samples, on p. 267. The paper distinguishes this example from open-population models with age and survival in §3. [Journal article](https://doi.org/10.1214/16-STS552); [Full text (Project Euclid)](https://projecteuclid.org/journals/statistical-science/volume-31/issue-2/Close-Kin-Mark-Recapture/10.1214/16-STS552.pdf).
