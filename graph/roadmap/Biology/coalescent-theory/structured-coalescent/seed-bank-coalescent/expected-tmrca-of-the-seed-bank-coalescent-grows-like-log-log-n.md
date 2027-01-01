# Mean time to the most recent common ancestor grows like log log n in the seed-bank coalescent

Let $c, K \in (0, \infty)$. For the [seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md) with seed-bank intensity $c$ and relative seed-bank size $1/K$, let $T_{\mathrm{MRCA}}[n]$ be the [hitting time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md) of a single block by its block-counting process started from $n$ active and no dormant blocks. Then $\mathbb E\, T_{\mathrm{MRCA}}[n]$ grows like $\log \log n$ up to constant factors:

$$0 < \liminf_{n \to \infty} \frac{\mathbb E\, T_{\mathrm{MRCA}}[n]}{\log \log n} \le \limsup_{n \to \infty} \frac{\mathbb E\, T_{\mathrm{MRCA}}[n]}{\log \log n} < \infty .$$

## Remarks

The source's claims beyond the statement above. It presents this growth, together with the coalescent's failure to [come down from infinity](the-seed-bank-coalescent-does-not-come-down-from.md), as a departure from [Kingman's coalescent](../../kingman-s-coalescent-and-watterson-s-estimator/integral-tmrca.md), and notes that the same order $\log \log n$ holds for the Bolthausen–Sznitman coalescent, citing Goldschmidt and Martin, its reference [9] (not read; unverified) (§1, p. 4).

## Depends on

- [Seed-bank coalescent: active/dormant lineages](seed-bank-coalescent-active-dormant-lineages.md)
- [Hitting time of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Lower bound of order log log n](lower-bound-on-the-expected-time-to-the-most-rec.md): the lower inequality.
- [Upper bound of order log log n](upper-bound-on-the-expected-time-to-the-most-rec.md): the upper inequality.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, *A new coalescent for seed-bank models*, Annals of Applied Probability 26 (2016), pp. 857–891, doi:10.1214/15-AAP1106, read as arXiv:1411.4747v3, the published version, with its arXiv page numbers: the introduction (§1, p. 4); Definition 4.5 and Theorem 4.6 with (4.13)–(4.15), whose proof the source splits into Propositions 4.8 and 4.12 (§4.2, pp. 23–24); Lemma 4.11 and its proof (§4.2, p. 27). <https://arxiv.org/abs/1411.4747v3>
