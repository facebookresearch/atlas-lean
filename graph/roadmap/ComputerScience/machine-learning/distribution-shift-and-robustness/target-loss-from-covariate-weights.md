# Target prediction loss from source covariate weights

To transport the loss of a fixed predictor, a change in the frequency of inputs can be corrected by an input-density ratio.

**Theorem (importance-weighted risk under covariate shift).** Let $P_X$ and $Q_X$ be source and target probability laws on $\mathbb R^d$ with measurable finite nonnegative Lebesgue densities $p_X$ and $q_X$, and let $\kappa_P, \kappa_Q$ be Markov conditional label kernels on $\{0, 1\}$ forming joint laws $P = P_X \otimes \kappa_P$ and $Q = Q_X \otimes \kappa_Q$. Assume $Q_X \ll P_X$ and that $\kappa_P = \kappa_Q$ $Q_X$-almost everywhere. Let $w(x) = q_X(x) / p_X(x)$ where $p_X(x) > 0$, set to $0$ where $p_X(x) = 0$. Then for any predictor $f$ and real-valued loss $L = \ell(X, Y, f(X))$, the totalized real Bochner integrals (returning $0$ when the integrand is not integrable) satisfy

$$
\mathbb E_Q[L]=\mathbb E_P[w(X)L].
$$

## Sources

- [Berkeley STAT 260, Lecture 20, Assumption 1.1 and §1.1](https://www.stat.berkeley.edu/~jsteinhardt/stat260/notes/lect20.pdf), eq. (3) for the fixed-predictor risk identity and eqs. (5)–(7) for cancellation of the common conditional law. The discussion before §1.1 identifies the support problem.
- Sugiyama, Krauledat and Müller, [“Covariate Shift Adaptation by Importance Weighted Cross Validation”](https://www.jmlr.org/papers/volume8/sugiyama07a/sugiyama07a.pdf), JMLR (2007), §2.1, eqs. (1)–(3), and §3, proof of Lemma 1, for the nonnegative loss, real feature densities and importance ratio. The display above concerns the risk identity, not the paper's leave-one-out estimator.
