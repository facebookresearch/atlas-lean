# Strong Markov property of piecing out

Let $X$ be a right-continuous strong Markov process with lifetime $k$ on a state space $S$ with cemetery point $\dagger$ adjoined. Let $\mu$ be an instantaneous distribution for rebirth, and let $Y$ with laws $(\widehat P_x)_{x\in S^\dagger}$ be the [piecing out of $X$](piecing-out-of-a-strong-markov-process.md) using $\mu$, where $S^\dagger=S\cup\{\dagger\}$.

There is a filtration $(\widehat{\mathcal F}_t)_{t\ge 0}$ on the product probability space for which $Y$ is adapted and strong Markov. That is, for each $x\in S^\dagger$, each stopping time $T$ of this filtration, each $u\ge 0$ and each bounded Borel function $f:S^\dagger\to\mathbb R$,

$$
\widehat E_x[f(Y_{T+u})\mid\widehat{\mathcal F}_T]
=\widehat E_{Y_T}[f(Y_u)]
\quad\widehat P_x\text{-almost surely on }\{T<\infty\}.
$$

Here $\widehat E_z$ denotes expectation under $\widehat P_z$, and $\widehat{\mathcal F}_T$ is the stopping-time $\sigma$-field. Take the test variable $f(Y_{T+u})$ to be zero on $\{T=\infty\}$. Starting at the cemetery point, the process stays there:

$$
\widehat P_\dagger(Y_t=\dagger\text{ for every }t\ge 0)=1.
$$

## Depends on

- [Piecing out a strong Markov process](piecing-out-of-a-strong-markov-process.md)
- [Filtrations and stopping times](../../../../Probability/martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)
- [Conditional expectation given a σ-field](../../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/conditional-expectation-given-a-sigma-field/conditional-expectation.md)

## Proof depends on

- [The shifted trajectory of a Markov chain restarts from its last state](../../../../Probability/markov-chains/construction-of-markov-chains/traj-map-shift-path-eq.md)

## Expansion

- Construct the filtration on the sequence of pieces and verify adaptedness. Lejay leaves the filtration implicit; Meyer gives a filtration in Section 1, (6), p. 469, under the right-process hypotheses of p. 466.
- Establish the stopping-time identity with the almost-sure shift condition on $\mu$ in Lejay's Section 3. Meyer's proof uses the pointwise shift condition in the definition on p. 467.

## Sources

- A. Lejay, [The snapping out Brownian motion](https://doi.org/10.1214/15-AAP1131), *The Annals of Applied Probability* 26 (2016), 1727–1742. IMS electronic reprint, arXiv:1606.08230v1, Section 3, pp. 5–6, especially Theorem 1 on p. 6, for the statement attributed there to Ikeda, Nagasawa and Watanabe, including the law from $\dagger$.
- P.-A. Meyer, [Renaissance, recollements, mélanges, ralentissement de processus de Markov](https://doi.org/10.5802/aif.593), *Annales de l'Institut Fourier* 25 (1975), 465–497, Section 1, pp. 466–469, definition of the rebirth kernel, (1)–(6) and Theorem 1; proof on pp. 469–473, especially (11)–(16) and the strong Markov conclusion on p. 473, for the right-process version.
