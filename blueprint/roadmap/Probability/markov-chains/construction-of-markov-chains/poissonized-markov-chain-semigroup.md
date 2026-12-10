# Semigroup and generator of a Markov chain on a Poisson clock

Let $(E,\mathcal E)$ be a measurable space whose singletons are measurable, let $\Pi$ be a Markov kernel on $E$ with $\Pi(x,E\setminus\{x\})=1$ for every $x\in E$, and let $c>0$. Run the jump-hold construction with the constant rate $c$, that is, with the jump kernel $K=c\,\Pi$: from a starting point $x\in E$, an embedded chain $(Z_n)_{n\geq0}$ with $Z_0=x$ and kernel $\Pi$ and, conditional on it, independent holding times $\tau_1,\tau_2,\ldots$, each exponential with parameter $c$; with $T_0=0$ and $T_k=\tau_1+\cdots+\tau_k$, set $X_t=Z_k$ for $t\in[T_k,T_{k+1})$. Then $(X_t)_{t\geq0}$ is a Markov process for its canonical filtration $\sigma(X_s,s\leq t)$, and its transition function acts on bounded measurable functions by

$$P_t f=\exp(tL)f=e^{-ct}\exp(tK)f,\qquad L=K-c\,I,\qquad Kf(x)=\int_E f(y)\,K(x,dy),$$

where $L$, the bounded generator, is $K-M_\lambda$ with $M_\lambda$ multiplication by the rate $\lambda(x)=K(x,E)=c$.

On a countable state space $\mathcal X$, uniformization introduces self-transitions. Let $X$ be a regular continuous-time Markov chain on $\mathcal X$ with jump matrix $p$ ($p_{xx}=0$ when $\nu_x>0$) and transition rates $\nu_x\leq\nu$ for a finite $\nu$. Its uniformized version $Y$, which has rate $\nu$ at every state and jump matrix $q_{xy}=\frac{\nu_x}{\nu}p_{xy}\mathbf 1_{\{y\neq x\}}+\bigl(1-\frac{\nu_x}{\nu}\bigr)\mathbf 1_{\{y=x\}}$, is identical in distribution to $X$, and

$$P_{xy}(t)=\sum_{n=0}^{\infty}q^{(n)}_{xy}\,e^{-\nu t}\frac{(\nu t)^n}{n!}.$$

When $\nu_x=\nu$ for every $x$, $P(t)=e^{-\nu t}\sum_{n\geq0}\frac{(\nu t)^n}{n!}p^n$ and the generator matrix is $Q=-\nu(I-p)$.

## Expansion

- Prove (derived, not stated in the sources) that the construction extends to a Markov kernel that may leave the state unchanged, on a Polish space $S$ with its Borel sigma-algebra: for a chain $(Y_j)_{j\geq0}$ with initial law $\mu$ and a Markov kernel $K$ on $S$, independent of a Poisson clock of rate $c>0$ with right-continuous counting process $N_t$, the process $X_t=Y_{N_t}$ is time-homogeneous Markov for the filtration $\mathcal F_t$ that records the clock up to time $t$ and the states $Y_0,\ldots,Y_{N_t}$, with $P_tf=e^{-ct}\sum_{j\geq0}\frac{(ct)^j}{j!}K^jf$ on bounded Borel functions and the bounded generator $c(K-I)$ in the supremum norm.

## Depends on

- [Markov chain construction theorem](markov-chain-construction.md)
- [Poisson process](../../point-processes/poisson-processes/is-poisson-process.md)
- [Filtrations and stopping times](../../martingales/stopping-times-and-martingale-problems/filtrations-and-stopping-times.md)

## Sources

- S. Jansen, *Markov jump processes*, lecture notes (26 January 2020), <https://www.math.lmu.de/~jansen/jump-processes.pdf>: Section 2.1 (setting: measurable singletons, a jump kernel $K=\lambda(x)\Pi(x,dy)$ with $\Pi(x,E\setminus\{x\})=1$), Section 2.2 (jump-hold construction), Definition 3 (Markov process for the canonical filtration), Theorem 19 in Section 2.3.2 (the non-explosive jump-hold process under $\mathbb P_x$ is a Markov process with the minimal solution as transition function, when that solution is stochastic), Proposition 29 (for bounded rates the minimal solution is stochastic and equals $\exp(tL)$) and Appendix A.2, p. 18 ($L=K-M_\lambda$; for a constant rate $P_t=\exp(-tM_\lambda)\exp(tK)$).
- Indian Institute of Science, [*Uniformization of Markov Processes*](https://ece.iisc.ac.in/~parimal/courses/spqt/2023/lecture-19.pdf), Lecture 19 (2023), Section 1, Definition 1.1 (jump matrix and rates), Section 2, equation (1) ($P(t)=e^{-\nu t}\sum_n(\nu t)^np^n/n!$ and $Q=-\nu(I-p)$ for a constant rate), and Section 2.1, Construction 2.1, Theorem 2.2 and Remark 4 (uniformization with self-transitions), all for a countable state space.
