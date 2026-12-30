# Upper bound on the expected time to the most recent common ancestor of the seed-bank coalescent

Let $c, K \in (0, \infty)$ and let $T_{\mathrm{MRCA}}[n]$ be the time to the most recent common ancestor of
$n$ initially active lineages in the [seed-bank coalescent](seed-bank-coalescent-active-dormant-lineages.md) with seed-bank intensity $c$ and
relative seed-bank size $1/K$. Then

$$\limsup_{n \to \infty} \frac{\mathbb E\, T_{\mathrm{MRCA}}[n]}{\log \log n} < \infty .$$

## Depends on

- [Seed-bank coalescent: active/dormant lineages](seed-bank-coalescent-active-dormant-lineages.md)
- [Hitting time of a continuous-time Markov chain](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/ctmc-hitting-time.md)

## Proof depends on

- [Coloured seed-bank coalescent coupling](coloured-seed-bank-coalescent-coupling.md)
- [Coupling inequalities and monotonicity of the coloured seed-bank coalescent](coloured-seed-bank-coalescent-dominance.md)
- [Expected time to the most recent common ancestor](../../kingman-s-coalescent-and-watterson-s-estimator/integral-tmrca.md)
- [Integral upper bound for the harmonic tail](../../../../Probability/martingales/optimal-stopping/secretary-problem/harmonic-tail-le-log-sub-log.md)
- [Strong Markov property for a.s.-finite stopping times](../../../../Probability/markov-chains/markov-and-strong-markov-properties/strong-markov-chain-ae-finite.md)
- [Mean hitting time, first-step equation](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/lintegral-ctmc-hitting-time.md)
- [Minimality of the mean hitting time](../../../../Probability/markov-chains/finite-continuous-time-markov-chains/hitting-times-of-finite-continuous-time-markov-c/lintegral-ctmc-hitting-time-le.md)
- [Finite Jensen inequality for concave functions](../../../../MeasureTheory/integration/jensen-s-inequality-for-integrals/jensen-s-inequality/finite-jensen-inequality-for-concave-functions.md)

## Expansion

For $n \ge 1$ initially active lineages in the coloured coalescent, let $N_t$ and $M_t$ count all
active and dormant blocks at time $t$, respectively. Let $\rho_n$ be the first time exactly one
active block contains a white label, and let $A_n$ count deactivations of blocks containing a white
label up to and including $\rho_n$.

For nonnegative integers $a,b$ with $a+b \ge 1$, write $T(a,b)$ for the time to one block from
$a$ active and $b$ dormant blocks. Write $\widetilde T(a,b)$ for the same hitting time in the
auxiliary chain with unchanged switching rates and with mergers suppressed whenever the number
of active blocks is less than the square root of the current total number of blocks.

The remaining prerequisites are:

- The mean stopping time bound $\mathbb E\rho_n \le 2$.
- The almost sure bound $N_{\rho_n}+M_{\rho_n} \le 1+A_n$ on the remaining block count and the
  asymptotic $\mathbb E A_n \sim 2c\log n$ as $n \to \infty$.
- A coupling under which $T(a,b) \le T(0,a+b) \le \widetilde T(0,a+b)$ almost surely.
- The bound $\mathbb E\widetilde T(0,m) \le C\log m$ for every integer $m \ge 1$, with a finite
  constant $C$ depending only on $c$ and $K$. The source gives the computations for
  this auxiliary bound only for $c = K = 1$ and leaves the general case to the reader.

## Sources

- J. Blath, A. González Casanova, N. Kurt and M. Wilke-Berenguer, "A new coalescent for seed-bank models", Annals of Applied Probability 26 (2016), 857–891, <https://doi.org/10.1214/15-AAP1106>, preprint <https://arxiv.org/abs/1411.4747>, Section 4, Definition 4.9, Lemmas 4.10 and 4.11, equations (4.25)–(4.27) and Proposition 4.12 (the upper half of Theorem 4.6).
