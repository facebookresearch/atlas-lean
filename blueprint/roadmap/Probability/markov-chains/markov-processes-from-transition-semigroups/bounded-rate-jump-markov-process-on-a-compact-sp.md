# Bounded-rate jump Markov process on a compact space by uniformization

Let $E$ be a compact metric space and $\mu$ a nonnegative finite Borel kernel on $E$. Suppose $x\mapsto\mu(x,\cdot)$ is weakly continuous, and write $m(x)=\mu(x,E)$ and $\lambda=\sup_x m(x)<\infty$. On the real continuous functions $C(E)$ with the supremum norm, set

$$Bf(x)=\int_E (f(y)-f(x))\,\mu(x,dy).$$

Then $B$ generates the uniformly continuous Feller semigroup $T_t=e^{tB}$, with generator domain all of $C(E)$. For any $\Lambda>\lambda$, use the probability kernel

$$K_\Lambda(x,dy)=\frac{\mu(x,dy)+(\Lambda-m(x))\delta_x(dy)}{\Lambda}$$

in [the Markov chain on a Poisson clock](../construction-of-markov-chains/poissonized-markov-chain-semigroup.md): take a chain $Y$ with this kernel and any initial distribution, independently of the Poisson clock $N$ of rate $\Lambda$, and set $X_t=Y_{N_t}$. A compact metric space is Polish, so the clock theorem applies: $X$ is Markov with piecewise constant càdlàg paths, finitely many rings on each bounded interval almost surely, and $T_t f(x)=\mathbb E_x[f(X_t)]$. For every $f\in C(E)$,

$$M_t^f=f(X_t)-f(X_0)-\int_0^t Bf(X_v)\,dv,\qquad t\geq 0,$$

is a martingale for the filtration recording the clock and the chain states observed by time $t$. For a fixed initial distribution the **state path law** is independent of $\Lambda$; the law of the clock and its marked rings is not.

## Depends on

- [Semigroup and generator of a Markov chain on a Poisson clock](../construction-of-markov-chains/poissonized-markov-chain-semigroup.md)

## Proof depends on

- [Exponential interarrivals give a Poisson process](../../point-processes/poisson-processes/is-poisson-process-count.md)
- [Markov chain construction theorem](../construction-of-markov-chains/markov-chain-construction.md) (Ionescu-Tulcea trajectories)
- [Skorokhod space D([0,T],E) for a metric space E: J1 topology and embeddings](../../convergence-of-measures/skorokhod-space/skorokhod-space-d-0-t-e-for-a-metric-space-e-j1.md)

## Proof

**From the finite kernel to the generator.** Write $Af(x)=\int_E f(y)\,\mu(x,dy)$. Weak continuity makes $Af$ continuous for every $f\in C(E)$, in particular $m=A1$ is continuous. Thus $Bf=Af-mf$ is continuous and $\lVert Bf\rVert_\infty\leq 2\lambda\lVert f\rVert_\infty$. In $K_\Lambda(x,\cdot)$ both summands are nonnegative and the total mass is one; on a Borel set $H$ the point-mass term uses the measurable function $\mathbf 1_H(x)$, so this is a probability kernel. On $C(E)$ its operator satisfies

$$K_\Lambda f=\Lambda^{-1}Af+(1-m/\Lambda)f,\qquad \Lambda(K_\Lambda-I)=B.$$

In particular $K_\Lambda$ preserves continuity and is a positive, constant-preserving contraction.

The clock theorem gives the transition kernel $P_t^\Lambda(x,dy)$ and its Poisson-series operator on bounded Borel functions. Restricting that series to $C(E)$ gives

$$T_t=e^{-\Lambda t}e^{\Lambda tK_\Lambda}=e^{tB},$$

since $K_\Lambda$ commutes with $I$. The Poisson weights sum to one, so this restriction is again a positive, constant-preserving contraction. The exponential of the bounded operator $B$ satisfies $T_0=I$, $T_{s+t}=T_sT_t$ and $\lVert T_h-I\rVert\leq e^{h\lVert B\rVert}-1$ for $h\geq0$. Differentiating its norm-convergent power series (the derivative series converges uniformly on bounded time intervals) gives $T'_t=T_tB=BT_t$, with right derivative at zero. This proves uniform continuity and identifies the generator on every $f\in C(E)$, not just on a core. In particular,

$$T_h f-f=\int_0^h T_u Bf\,du\quad\text{in } C(E),\qquad h\geq0.$$

**The compensating integral.** Let $\mathcal F_s$ be the clock-and-observed-states filtration above, not a filtration revealing future chain states. The clock theorem gives $\mathbb E[g(X_{s+u})\mid\mathcal F_s]=T_u g(X_s)$ for $g=f$ and $g=Bf$. The adapted paths $Bf(X_v)$ are càdlàg and bounded: their integral through $t$ is $\mathcal F_t$-measurable (take deterministic Riemann sums) and bounded by $t\lVert Bf\rVert_\infty$. Thus $M_t^f$ is adapted and integrable. For $0\leq s\leq t$, set $h=t-s$. By bounded conditional Fubini on $[0,h]$ and the integrated operator identity,

$$\mathbb E\!\left[\int_s^t Bf(X_v)\,dv\,\middle|\,\mathcal F_s\right]
 =\int_0^h (T_uBf)(X_s)\,du=(T_hf-f)(X_s).$$

This is precisely the conditional expectation of $f(X_t)-f(X_s)$, so the martingale increment has conditional mean zero. The argument includes $s=0$ and $s=t$; $M_0^f=0$.

**Which law is independent of the clock?** For each $x,t$, the measures $P_t^\Lambda(x,\cdot)$ for two admissible rates agree on continuous tests because both act there as $e^{tB}$. This determines the measures, not just the operators on those tests: for a nonempty closed set $F$, the continuous functions $(1-n\,d(\cdot,F))_+$ decrease to $\mathbf 1_F$. Agreement extends by bounded convergence to closed sets, hence to their generated Borel sigma-field. With the same initial distribution, iterating these equal transition kernels gives equal finite-dimensional distributions and therefore equal laws on the sigma-field generated by the state coordinates on $[0,\infty)$.

On $D([0,T],E)$ for $0<T<\infty$, the Skorokhod prerequisite gives Borel measurability of evaluations; that fact alone does not give the reverse sigma-field inclusion. For the finite-jump paths here one can compare $J_1$-Borel laws directly. Sample at $kT/2^n$, holding each sample up to the next grid point and keeping the sample at $T$. For fixed $n$ the step-path map from the vector of samples is continuous in $J_1$ (use the identity time change), so the approximants have the same law. On a path with finitely many jumps, sufficiently fine grids round its interior jump times up to distinct interior grid points. A piecewise linear time change aligns these times, fixes $0,T$, and moves time by at most $T/2^n$; a jump at $T$ is retained exactly. The approximants therefore converge in $J_1$ to the state path: after the time change their values agree throughout, since the paths are constant between jumps. This limit of measurable step paths gives a Borel path-valued version (use a constant path on the null event of explosion). Bounded convergence on bounded continuous path tests now gives equal Borel laws, since such tests determine probability measures on a metric space. This is equality in distribution, not a pathwise identification of two constructions.

**Rings and changes of state.** At $x$ a ring changes state with probability $\mu(x,E\setminus\{x\})/\Lambda$, which need not equal $m(x)/\Lambda$: both the added holding mass and any mass $\mu(x,\{x\})$ leave the state unchanged. In particular $\Lambda=1+\lambda$ always works. When $\lambda=0$, $\mu=0$, $K_1(x,\cdot)=\delta_x$, $B=0$, and the state path is constant although the clock rings. For a constant refresh kernel $\mu(x,\cdot)=q\nu$, where $q\geq0$ and $\nu$ is a probability measure, $Bf=q(\nu f-f)$ with $\nu f=\int f\,d\nu$. A ring refreshes from $\nu$ with probability $q/\Lambda$; even a refresh need not change the state.

For a nonconstant example on $E=\{0,1\}$, take the rows of $\mu$ in that order to be $(1,2)$ and $(1,3)$. The total masses are $3,4$, but the two off-diagonal rates are $2,1$. For clocks $5$ and $8$, the probabilities of moving from $0$ at a ring are respectively $2/5$ and $1/4$. In either case $p(t)=\mathbb P_0(X_t=1)$ satisfies $p'=2(1-p)-p$, by applying $T'_t=T_tB$ to $\mathbf1_{\{1\}}$. Thus $p(t)=2(1-e^{-3t})/3$ for both clocks, whereas their probabilities of no ring by time $t$ are $e^{-5t}$ and $e^{-8t}$.

## Expansion

Separate the bounded-generator argument on $C(E)$ from the martingale argument for the observed ring filtration. In relating the latter to the source, distinguish the filtration used for the generator–martingale identity from the clock-and-states filtration used in the conditional calculation above.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://onlinelibrary.wiley.com/doi/book/10.1002/9780470316658>, Chapter 4 (jump processes with bounded generators).
- J. R. Norris, *Markov Chains*, Cambridge University Press (1997), <https://www.statslab.cam.ac.uk/~jrn10//Markov/> (uniformization).
