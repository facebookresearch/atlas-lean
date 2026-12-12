# Hsu-Kakade-Zhang: a spectral algorithm learns hidden Markov models

A spectral algorithm using singular vectors of empirical pair and triple statistics learns an observable-operator representation of a hidden Markov model, with sample size polynomial in the inverse singular values and in an effective alphabet size.

**Theorem (Hsu–Kakade–Zhang).** Let a discrete HMM have $m$ hidden states, observation alphabet $[n]$, initial law $\pi$, transition matrix $T$ and observation matrix $O\in\mathbb R^{n\times m}$, satisfying the rank condition: $\pi>0$ entrywise and $\operatorname{rank}(T)=\operatorname{rank}(O)=m$. Let $P_1$, $P_{2,1}$ and $P_{3,x,1}$ ($x\in[n]$) be the vector of probabilities of $x_1$, the matrix $[P_{2,1}]_{ij}=\Pr[x_2=i,x_1=j]$ and the matrices $[P_{3,x,1}]_{ij}=\Pr[x_3=i,x_2=x,x_1=j]$, and $\sigma_m(\cdot)$ the $m$-th largest singular value. For $k\le n$ let $\epsilon(k)=\min\{\sum_{j\in S}\Pr[x_2=j]:S\subseteq[n],|S|=n-k\}$ and $n_0(\varepsilon)=\min\{k:\epsilon(k)\le\varepsilon\}$. The algorithm takes $\hat U$ the top $m$ left singular vectors of the empirical $\hat P_{2,1}$ and sets $\hat b_1=\hat U^\top\hat P_1$, $\hat b_\infty=(\hat P_{2,1}^\top\hat U)^{+}\hat P_1$ and $\hat B_x=(\hat U^\top\hat P_{3,x,1})(\hat U^\top\hat P_{2,1})^{+}$, and estimates $\widehat{\Pr}[x_{1:t}]=\hat b_\infty^\top\hat B_{x_t}\cdots\hat B_{x_1}\hat b_1$. There is an absolute constant $C$ such that for all $\epsilon,\eta\in(0,1)$ and $t\ge1$, with $\varepsilon_0=\sigma_m(O)\sigma_m(P_{2,1})\epsilon/(4t\sqrt m)$, if the number $N$ of i.i.d. triples satisfies

$$
N\ge C\,\frac{t^2}{\epsilon^2}\Big(\frac{m}{\sigma_m(O)^2\sigma_m(P_{2,1})^4}+\frac{m\,n_0(\varepsilon_0)}{\sigma_m(O)^2\sigma_m(P_{2,1})^2}\Big)\log\frac1\eta,
$$

then with probability at least $1-\eta$,

$$
\sum_{x_1,\dots,x_t}\big|\widehat{\Pr}[x_1,\dots,x_t]-\Pr[x_1,\dots,x_t]\big|\le\epsilon .
$$

## Expansion

In the population, $b_1=(U^\top O)\pi$, $b_\infty^\top=\mathbf 1^\top(U^\top O)^{-1}$ and $B_x=(U^\top O)A_x(U^\top O)^{-1}$ with $A_x=T\operatorname{diag}(O_{x,\cdot})$, so products of the $B_x$ reproduce sequence probabilities exactly. Matrix perturbation bounds for singular subspaces and pseudo-inverses, combined with concentration of empirical frequencies, control the accumulated error over $t$ steps; the term $n_0(\varepsilon_0)$ accounts for the total error over the observation operators, which cannot be controlled by singular values alone when the alphabet is large. A good expansion adds pages for the observable-operator representation, singular-subspace perturbation and error propagation through operator products.

## Depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)

## Proof depends on

- [Hidden Markov model](../../probabilistic-graphical-models/hidden-markov-models/hmm.md)
- [The forward algorithm computes the likelihood](../../probabilistic-graphical-models/hidden-markov-models/likelihood-eq-sum-forward.md)

## Sources

- D. Hsu, S. M. Kakade, T. Zhang, *A spectral algorithm for learning hidden Markov models*, Journal of Computer and System Sciences 78(5):1460-1480, 2012 (numbering as in arXiv:0811.4413v6). Condition 1, Lemma 3, equation (1) and Theorem 6. <https://doi.org/10.1016/j.jcss.2011.12.025>
