# Semigroup and generator of a Markov chain on a Poisson clock

Let $S$ be a Polish space with its Borel sigma-algebra, let $\mu$ be a probability measure on $S$, and let $K$ be a Markov kernel on $S$. Take a chain $(Y_j)_{j\geq 0}$ with initial law $\mu$ and kernel $K$, independent of a Poisson clock of rate $c>0$. Use its right-continuous counting version $N_t=\#\{j\geq 1:T_j\leq t\}$, where $T_j$ is the $j$th ring time. Set $X_t=Y_{N_t}$, and let $\mathcal F_t$ record the clock up to time $t$ and the states $Y_0,\ldots,Y_{N_t}$ observed by then. The paths of $X$ are almost surely piecewise constant and càdlàg with finitely many jumps on bounded intervals. A ring at which the chain stays put is not a state change.

The process is time-homogeneous Markov for $(\mathcal F_t)$. Its transition operators on bounded Borel functions are

$$P_t f(x)=e^{-ct}\sum_{j=0}^{\infty}\frac{(ct)^j}{j!}(K^j f)(x),\qquad Kf(x)=\int_S f(y)\,K(x,dy).$$

Here $K^0$ is the identity. In the supremum norm on bounded Borel functions the generator is the bounded operator $c(K-I)$.

## Depends on

- [Markov chain construction theorem](markov-chain-construction.md)
- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)

## Proof

Between successive rings $X$ takes the current value of the chain; it takes the new value at the ring. The Poisson clock has finitely many rings in every bounded interval almost surely, so these paths have the stated regularity.

Fix $s,t\geq 0$. On $\{N_s=n\}$ the observed chain history ends at $Y_n$. The future clock increment $N_{s+t}-N_s$ is independent of both the past clock and the chain, with Poisson law of mean $ct$. Conditional on the observed chain history, the conditional mean of $f(Y_{n+j})$ is $K^j f(Y_n)$ by the discrete Markov property. Conditioning first on the increment and then summing its probabilities gives $\mathbb E[f(X_{s+t})\mid\mathcal F_s]=P_t f(X_s)$. This also shows that the transition law does not depend on $\mu$.

The operator $K$ is a contraction in the supremum norm, so the series converges in operator norm and equals $e^{-ct}e^{ctK}=e^{tc(K-I)}$. Its derivative at zero in operator norm is $c(K-I)$.

## Sources

- S. Jansen, *Markov jump processes*, lecture notes, Section 2.2 (embedded chain and holding-time construction on a general state space) and Appendix A.2 (bounded generator and the constant-rate factorization of its semigroup).
- J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, Sections 2.6 and 2.9 (finite-state uniformization).
