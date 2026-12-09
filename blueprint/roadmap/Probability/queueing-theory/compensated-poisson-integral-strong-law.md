# Strong law for a compensated Poisson integral

Let $N$ be a Poisson counting process of rate $\lambda>0$ with arrival times $T_1,T_2,\ldots$. Assume $N$ is adapted to a filtration $(\mathcal F_t)$ and the increments after $t$ are independent of $\mathcal F_t$. For each real predictable process $H$ with a deterministic bound $|H_s|\le C$, define

$$
M_t=\sum_{k=1}^{N_t}H_{T_k}-\lambda\int_0^t H_s\,ds.
$$

Then $M_t/t\to0$ almost surely as $t\to\infty$ through real times. In particular, $M_{T_n}/T_n\to0$ almost surely, since $T_n\to\infty$ almost surely.

## Depends on

- [Poisson process](../point-processes/poisson-processes/is-poisson-process.md)

## Proof depends on

- [Predictable integrals against a compensated Poisson process](compensated-poisson-integral.md)
- [Doob's finite-horizon maximal inequality](../martingales/doob-s-maximal-inequalities/doob-sq-maximal-ineq.md)
- [First Borel–Cantelli lemma](../foundations/borel-cantelli-lemmas/first-borel-cantelli-lemma/measure-limsup-at-top-eq-zero.md)
- [Divergence of renewal epochs](../point-processes/renewal-processes/ae-tendsto-arrival-time.md)

## Proof sketch

The sum minus the time integral is the compensated Poisson integral $M_t=\int_{(0,t]}H_s\,d(N_s-\lambda s)$. It is a càdlàg martingale, and the isometry gives $\mathbb E[M_t^2]\le\lambda C^2t$. Apply Doob's inequality on nested finite dyadic grids of $[0,2^{m+1}]$, including both endpoints. By right-continuity the grid maxima increase to the supremum over the interval. Thus for every $\varepsilon>0$,

$$
\mathbb P\!\left(\sup_{0\le s\le 2^{m+1}}|M_s|>\varepsilon 2^m\right)
\le \frac{4\,\mathbb E[M_{2^{m+1}}^2]}{\varepsilon^2 2^{2m}}
\le \frac{8\lambda C^2}{\varepsilon^2 2^m}.
$$

The bound is summable in $m$. By Borel–Cantelli, eventually $|M_t|/t\le\varepsilon$ throughout each interval $[2^m,2^{m+1}]$. Taking $\varepsilon=1/j$ for all positive integers $j$ gives the limit on one event of probability one.

## Sources

- D. Lépingle, [*Sur le comportement asymptotique des martingales locales*](https://www.numdam.org/item/SPS_1978__12__148_0.pdf), Séminaire de probabilités XII (1978), §1, Proposition 1 and Théorème 1, pp. 148–150. For $A_t=\langle M\rangle_t=\lambda\int_0^t H_s^2\,ds\le\lambda C^2t$, the proposition gives convergence of $M_t$ where $A_\infty<\infty$; the theorem with $f(x)=1+x$ gives $M_t/(1+A_t)\to0$ where $A_\infty=\infty$.
- A. Eberle, [*Stochastic Analysis*](https://wt.iam.uni-bonn.de/fileadmin/WT/Inhalt/people/Andreas_Eberle/StoAn_19/StochasticAnalysis2019.pdf), November 1, 2019, §2.2, (2.7) and (2.9) for the bracket, and p. 49 for the maximal inequality for right-continuous martingales.
