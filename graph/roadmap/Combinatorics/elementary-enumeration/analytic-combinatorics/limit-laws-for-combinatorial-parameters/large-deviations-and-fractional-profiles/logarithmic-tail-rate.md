# Logarithmic tail rates on an interval

Let $X_n$ be integrable real random variables and let $\beta_n>0$ tend to infinity. Assume $\mathbb E[X_n]/\beta_n\to\xi$, where $x_0\le\xi\le x_1$ and $\xi\ne0$. A logarithmic tail rate at speed $\beta_n$ on $[x_0,x_1]$ is a function $W:[x_0,x_1]\to\mathbb R$, positive off $\xi$, satisfying the following limits at each fixed $x$ in the corresponding range:

$$
\begin{aligned}
\lim_{n\to\infty}\beta_n^{-1}\log\mathbb P(X_n\le\beta_n x)&=-W(x) && (x_0\le x\le\xi),\\
\lim_{n\to\infty}\beta_n^{-1}\log\mathbb P(X_n\ge\beta_n x)&=-W(x) && (\xi\le x\le x_1).
\end{aligned}
$$

Use the extended-real logarithm, with $\log 0=-\infty$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.10, Definition IX.5 and Eq. (84), printed pp. 699–700](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned implementation convention: Mathlib’s [`ENNReal.log` and `ENNReal.log_zero`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/SpecialFunctions/Log/ENNRealLog.lean#L40-L52).
