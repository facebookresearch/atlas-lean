# Expected number of parent–offspring matches

Consider a closed pool of $N_A\ge2$ adults, containing the two **distinct** parents of each of $n_J\ge1$ sampled juveniles. Draw a uniform sample of $1\le n_A\le N_A$ distinct adults, independently of the juvenile sample and its parentage. Count every matching adult–juvenile pair once; call the total $H$. Then

$$\mathbb E[H\mid\text{juveniles and their parents}]=\frac{2n_A n_J}{N_A}.$$

For a fixed juvenile the number of its parents in the adult sample is the number of [marked items in a uniform sample](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md) with two marked adults. Sum its expectation over juveniles. Siblings may share parents: linearity of expectation does not require the match counts to be independent. Matching the expectation to the observed count gives $2n_A n_J/H$ **only when $H>0$**. Unbiasedness of $H$ for its expected count does not imply unbiasedness of that inverse estimator for census size. No effective-population-size parameter appears in this argument.

## Depends on

- [Marked items in a uniform random sample](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/marked-items-in-a-uniform-random-sample.md)

## Proof depends on

- [First moment of the hypergeometric distribution](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/hypergeometric-distribution/sum-mul-hypergeometric-real.md)

## Sources

- M. V. Bravington, H. J. Skaug and E. C. Anderson, “Close-Kin Mark-Recapture,” *Statistical Science* 31 (2016), 259–274, §1 and Figure 1 (the elementary parent–offspring comparison). The paper distinguishes this example from open-population models with age and survival in §3. [Journal article](https://doi.org/10.1214/16-STS552).
