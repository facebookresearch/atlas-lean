# Propp-Wilson coupling from the past

Running coupled copies of a Markov chain from all initial states at ever earlier times with shared randomness, and reading off the common value at time zero once they coalesce, gives an exact sample from the stationary law.

**Theorem (Propp–Wilson).** Let $S$ be a finite set, $(U_t)_{t\in\mathbb{Z}}$ i.i.d. random variables, and $\phi:S\times\mathcal{U}\to S$ an update function such that $x\mapsto\phi(x,U)$ defines an irreducible aperiodic Markov chain with stationary law $\pi$. For $T\ge1$ let $F_{-T}^0=\phi(\cdot,U_{-1})\circ\cdots\circ\phi(\cdot,U_{-T})$. If, almost surely, $F_{-T}^0$ is constant for some $T$ (coalescence), then with $T^\ast=\min\{T:F_{-T}^0\text{ is constant}\}$ the common value $F_{-T^\ast}^0(x)$ has law exactly $\pi$; the same holds when $T$ is searched along the doubling sequence $1,2,4,\dots$ reusing the same $U_t$. If $S$ is partially ordered with a maximum $\hat1$ and a minimum $\hat0$ and $\phi(\cdot,u)$ is monotone for each $u$, it suffices to check $F_{-T}^0(\hat0)=F_{-T}^0(\hat1)$, and the expected coalescence time is bounded by a constant multiple of $\max\{1,t_{\mathrm{mix}}\}\max\{1,\log\ell\}$, with $t_{\mathrm{mix}}$ the mixing time and $\ell$ the length of the longest chain in $S$.

Running forward from time $0$ and stopping at coalescence can give a biased sample and is not exact in general. It can also be exact: an update that ignores its old state and draws a fresh fair bit is already constant at step one and yields exactly the stationary fair law. Going back in time with the same randomness is what makes the output exact in every case.

## Expansion

Define grand couplings by update functions and the backward compositions $F_{-T}^0$. Prove exactness: once $F_{-T}^0$ is constant it stays constant for larger $T$, and $F_{-T}^0(x)$ converges in distribution to $\pi$ for each $x$, so the coalesced value has law $\pi$. Prove the monotone reduction from order preservation. Bound the expected coalescence time through the probability that the top and bottom chains have met, using the mixing time and the height of the poset.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. G. Propp and D. B. Wilson, *Exact sampling with coupled Markov chains and applications to statistical mechanics*, Random Structures and Algorithms 9(1–2) (1996), 223–252, <https://doi.org/10.1002/(SICI)1098-2418(199608/09)9:1/2%3C223::AID-RSA14%3E3.0.CO;2-O>.
