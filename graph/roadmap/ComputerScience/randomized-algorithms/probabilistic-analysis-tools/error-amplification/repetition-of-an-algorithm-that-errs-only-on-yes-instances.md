# Independent repetition of an algorithm that errs only on yes-instances

Let $L \subseteq \{0,1\}^*$ be a language, and let $A$ be a randomized algorithm that runs in polynomial time
on every input and every sequence of coin flips, such that for every $x \in \{0,1\}^*$: if $x \in L$, then
$A$ accepts $x$ with probability at least $1/2$; and if $x \notin L$, then $A$ accepts $x$ with probability
$0$. Let $p$ be a polynomial with $p(n) \in \mathbb N$ for every $n \in \mathbb N$, and let $A'$ be the
algorithm that, on an input $x$, runs $A$ on $x$ independently $p(|x|)$ times and accepts if and only if at
least one run accepts (so $A'$ rejects when $p(|x|) = 0$). The runs are independent: writing $1$ for accept
and $0$ for reject, the outputs of the $p(|x|)$ runs are independent random variables, each distributed as
the output of $A$ on $x$. Then for every $x \in \{0,1\}^*$ the probability that $A'$ errs on $x$, that is,
accepts $x$ when $x \notin L$ or rejects $x$ when $x \in L$, is at most $2^{-p(|x|)}$.

## Depends on

- [Las Vegas and Monte Carlo algorithms](../las-vegas-and-monte-carlo-algorithms-in-machine-models.md)
- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Probabilistic polynomial-time Turing machines](../../../cryptography/security-games/asymptotic-security/probabilistic-polynomial-time-turing-machines.md)

## Proof depends on

- [Independence of σ-fields, random variables and events](../../../../Probability/foundations/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [All Miss le exp](../all-miss-le-exp.md)

## Sources

- S. P. Vadhan, *Pseudorandomness*, Foundations and Trends in Theoretical Computer Science 7 (1–3) (2011), 1–336, doi:10.1561/0400000010, read in the published version on the author's website, <https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf>: Section 2.2.1, p. 17 (randomized algorithms with a coin-tossing black box that supplies unbiased, independent random bits) and Section 2.2.2, p. 18 (running time of a randomized algorithm over every input and every sequence of random bits, and Definition 2.9, the class RP) and p. 19 (the error probability of an algorithm as in Definition 2.9 can be reduced to $2^{-p(n)}$, for every polynomial $p$, by running it $p(n)$ times independently and accepting if and only if at least one run accepts).
