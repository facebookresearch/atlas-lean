
# Markov multiplicative process with reset

Let $\mathcal N = \{1, \dots, N\}$ be a finite set of types. The data are:

- a stochastic matrix $\Pi = (\pi_{n n'})$ of type transitions;
- survival probabilities $\Upsilon = (\upsilon_{n n'})$ with entries in $[0, 1]$;
- a distribution $\varpi$ on $\mathcal N$ of types upon reset;
- distributions $\Gamma_{n n'}$ on $(0, \infty)$ of gross growth rates $G_{n n'}$.

A *Markov multiplicative process with reset* is a homogeneous Markov chain $(S_t, J_t)$ on $(0, \infty) \times \mathcal N$ generated from $(S_t, J_t) = (s, n)$ as follows. Draw $J^*_{t+1} = n'$ with probability $\pi_{n n'}$. With probability $1 - \upsilon_{n n'}$ a *reset* occurs: $S_{t+1} = 1$ and $J_{t+1}$ is drawn from $\varpi$. Otherwise $J_{t+1} = n'$ and $S_{t+1} = G_{n n'} s$, with $G_{n n'}$ drawn from $\Gamma_{n n'}$ independently of the past.

Let $\psi_{n n'}(z) = \mathbb E[G_{n n'}^z]$, let

$$\mathcal I = \{z \in \mathbb R : \psi_{n n'}(z) < \infty \text{ for all } n, n'\},$$

and for $z \in \mathcal I$ let $A(z)$ be the matrix with entries $\pi_{n n'}\, \upsilon_{n n'}\, \psi_{n n'}(z)$, with spectral radius $\rho(A(z))$. *Assumption 1* requires:

1. $\Pi \circ \Upsilon$ is irreducible;
2. some $n, n'$ have $\pi_{n n'} > 0$ and $\upsilon_{n n'} < 1$;
3. $\psi_{n n'} \equiv 1$ whenever $\pi_{n n'} \upsilon_{n n'} = 0$.

Let $\mathcal I_- = \{z \in \mathcal I : \rho(A(z)) < 1\}$. In a stationary process, $p$ is the stationary distribution of $J_t$, $q_n = \sum_{n'} \pi_{n n'} (1 - \upsilon_{n n'})$ is the probability of reset from type $n$, and $r = \sum_n p_n q_n$ is the probability of reset.

The actual type-transition probabilities are

$$P_{nk}=\pi_{nk}\upsilon_{nk}+q_n\varpi_k.$$

The first term requires a surviving proposal of type $k$. The second includes resets after
**any** proposal, including a proposal of type $k$. Since the sum does not depend on the
current size, projecting a stationary joint law onto types gives $pP=p$. This is a
consequence of stationarity, not an assertion that a stationary joint law exists.

## Sources
- B. K. Beare and A. A. Toda, "Determination of Pareto exponents in economic models driven by Markov multiplicative processes", *Econometrica* 90(4):1811–1833, 2022, <https://doi.org/10.3982/ECTA17984> (version read: the typeset journal article): Section 2 (the process and its kernel (3)), Section 3 (the MGFs (7)), and Section 4 (Assumption 1, $\mathcal I$, $A(z)$ in (9), $\mathcal I_-$, $p$, $q$ and $r$).
- Beare and Toda, [arXiv:1712.01431v5](https://arxiv.org/abs/1712.01431v5), §§2–4. Equation (3) gives the size-threshold and type probabilities. The formula for the actual-type row above sums the reset contributions over all proposed types.
