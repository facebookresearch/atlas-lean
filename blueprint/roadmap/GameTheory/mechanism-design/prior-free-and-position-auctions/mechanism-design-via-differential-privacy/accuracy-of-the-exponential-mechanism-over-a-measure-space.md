# Accuracy of the exponential mechanism over a measure space

For the [exponential mechanism](the-exponential-mechanism-over-a-measure-space.md) let $S_t = \{ r : q(d, r) > \mathrm{OPT} - t \}$ and $\overline S_{2t}$ the complement of $S_{2t}$. Then the output lies in $\overline S_{2t}$ with probability at most $e^{-\varepsilon t} / \mu(S_t)$, and for every $t$ with

$$
t \ge \frac{1}{\varepsilon} \ln \frac{\mathrm{OPT}}{t\, \mu(S_t)}
$$

the expected score satisfies $\mathbb E[q(d, \mathcal E_q^\varepsilon(d))] \ge \mathrm{OPT} - 3t$.

## Proof sketch

The ratio of the probabilities of $\overline S_{2t}$ and $S_t$ is a ratio of integrals of $\exp(\varepsilon q)$ with the same normalizer; on $\overline S_{2t}$ the integrand is at most $e^{-\varepsilon t}$ times its value anywhere on $S_t$. Under the condition on $t$ the score is at least $\mathrm{OPT} - 2t$ with probability at least $1 - t/\mathrm{OPT}$, and $(1 - t/\mathrm{OPT})(\mathrm{OPT} - 2t) \ge \mathrm{OPT} - 3t$.

## Depends on

- [The exponential mechanism over a measure space](the-exponential-mechanism-over-a-measure-space.md)

## Proof depends on

None.

## Sources

- Frank McSherry and Kunal Talwar, "Mechanism Design via Differential Privacy", 48th Annual IEEE Symposium on Foundations of Computer Science (FOCS 2007), 94–103, doi:10.1109/FOCS.2007.66, Section 3.2, Lemma 7 and Theorem 8 with their proofs (p. 99).
