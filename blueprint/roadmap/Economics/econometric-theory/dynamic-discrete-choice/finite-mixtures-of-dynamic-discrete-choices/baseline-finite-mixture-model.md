# Baseline finite mixture model of dynamic discrete choices

Agents belong to one of $M > 0$ unobserved types $m = 1, \dots, M$ with probabilities $\pi_m > 0$. Each is observed for $T > 0$ periods, choosing $a_t \in A = \{0, 1\}$ in an observed state $x_t \in X$. The state space is discrete and need not be finite; mixing probabilities, initial distributions, choice laws and transition laws are normalized probability mass functions. Under the _baseline assumptions_ the choice probabilities $P^m(a_t \mid x_t)$ do not depend on $t$ or on lagged $(x_{t-1}, a_{t-1})$ given $x_t$, and the state transition $f_t(x_t \mid \{x_\tau, a_\tau\}_{\tau=1}^{t-1}) > 0$ is common to all types. Transitions may depend on time and the entire preceding history. The distribution of a history is then

$$
P(\{a_t, x_t\}_{t=1}^T) = \sum_{m=1}^M \pi_m\, p^{*m}(x_1, a_1) \prod_{t=2}^T f_t(x_t \mid \{x_\tau, a_\tau\}_{\tau=1}^{t-1})\, P^m(a_t \mid x_t),
$$

with type-specific initial distributions $p^{*m}$. The product is $1$ when $T=1$. Lean represents observations as action-state pairs, uses zero-based periods and `false`/`true` for actions $0$/$1$, and ignores the transition argument at period zero.

For $1 \le s \le T$, let $P^{(s)}$ be the history law of the model truncated to its first $s$ periods, preserving its weights, initial distributions, choices and preceding transition laws. These are observable prefix marginals:
$$
P^{(s)}(u)=\sum_{v\in(A\times X)^{T-s}}P(u\mathbin{\Vert}v).
$$
Here $u\mathbin{\Vert}v$ denotes concatenation, and sums over possibly infinite discrete spaces are `tsum`. Since the transition function is nonparametrically identified directly from the observed data on preceding histories of positive probability, it may be treated as known there:
$$
f_t(x\mid u)=
\frac{\sum_{a\in A}P^{(t)}(u,(a,x))}{P^{(t-1)}(u)}
\qquad
(2\le t\le T,\ P^{(t-1)}(u)>0).
$$
Its values on zero-probability preceding histories are supplied as part of the model.

As $f_t > 0$, dividing by it gives the observable function

$$
\tilde P(\{a_t, x_t\}_{t=1}^T)
=
\frac{P(\{a_t,x_t\}_{t=1}^T)}
{\prod_{t=2}^T f_t(x_t\mid\{x_\tau,a_\tau\}_{\tau=1}^{t-1})}
=
\sum_{m=1}^M \pi_m\, p^{*m}(x_1, a_1) \prod_{t=2}^T P^m(a_t \mid x_t),
$$

which is $0$ on histories of probability $0$. The mixture equality holds on baseline models. Write $\tilde P^{(s)}$ for the corresponding transition-adjusted prefix law.

Write $\lambda^{*m}_\xi = p^{*m}((a_1, x_1) = (1, \xi))$ and $\lambda^m_\xi = P^m(a = 1 \mid x = \xi)$ for $\xi \in X$, $V = \operatorname{diag}(\pi_1, \dots, \pi_M)$ and $D_k = \operatorname{diag}(\lambda^{*1}_k, \dots, \lambda^{*M}_k)$. For $\xi_1, \dots, \xi_{M-1} \in X$, $L$ is the $M \times M$ matrix whose $m$-th row is $(1, \lambda^m_{\xi_1}, \dots, \lambda^m_{\xi_{M-1}})$. From $T = 3$ observed periods with every $a_t = 1$, the observable functions

$$
F^*_{x_1, x_2, x_3} = \sum_m \pi_m \lambda^{*m}_{x_1}\lambda^m_{x_2}\lambda^m_{x_3}, \quad F_{x_2, x_3} = \sum_m \pi_m \lambda^m_{x_2}\lambda^m_{x_3},
$$

and their marginals $F^*_{x_1, x_2}$, $F^*_{x_1}$, $F_{x}$ are arranged, for $k \in X$, into the $M \times M$ matrices $\mathbf{P}$, with entries $1$, $F_{\xi_j}$ and $F_{\xi_i, \xi_j}$, and $\mathbf{P}_k$, with entries $F^*_k$, $F^*_{k, \xi_j}$ and $F^*_{k, \xi_i, \xi_j}$, in the same pattern.

Precisely, for every baseline three-period model,
$$
F^*_{k,x,y}=\tilde P((1,k),(1,x),(1,y)),\qquad
F_{x,y}=\sum_{(a,z)\in A\times X}\tilde P((a,z),(1,x),(1,y)).
$$
The lower-order functions have both parameter formulas and observable prefix identities:
$$
F^*_{k,x}
=\sum_m\pi_m\lambda^{*m}_k\lambda^m_x
=\tilde P^{(2)}((1,k),(1,x)),
$$
$$
F^*_k=\sum_m\pi_m\lambda^{*m}_k
=\tilde P^{(1)}((1,k)),
\qquad
F_x=\sum_m\pi_m\lambda^m_x
=\sum_{(a,z)\in A\times X}\tilde P^{(2)}((a,z),(1,x)).
$$
Their action marginal identities in the adjusted three-period law, with later states fixed, are
$$
F^*_{k,x}=\sum_{a\in A}\tilde P((1,k),(1,x),(a,y)),
$$
$$
F^*_k=\sum_{a,b\in A}\tilde P((1,k),(a,x),(b,y)),
\qquad
F_x=\sum_{(a,z)\in A\times X}\sum_{b\in A}
\tilde P((a,z),(1,x),(b,y)).
$$
These identities hold for every fixed $k,x,y\in X$. The later fixed states are not summed out after transition adjustment.

The matrix patterns are explicitly
$$
\mathbf P=
\begin{pmatrix}
1 & (F_{\xi_j})_j\\
(F_{\xi_i})_i & (F_{\xi_i,\xi_j})_{i,j}
\end{pmatrix},
\qquad
\mathbf P_k=
\begin{pmatrix}
F^*_k & (F^*_{k,\xi_j})_j\\
(F^*_{k,\xi_i})_i & (F^*_{k,\xi_i,\xi_j})_{i,j}
\end{pmatrix}.
$$
Lean indexes the distinguished first row or column by `none` and the other indices by `some j` for `j : Fin (M - 1)`, giving $M$ indices when $M>0$.

The parameters $\{\pi_m, p^{*m}, P^m\}$ are _nonparametrically identified_ if they are uniquely determined, up to a permutation of the types, by the distribution of the observed histories. Precisely, a baseline model is identified if every baseline model with the same $M$, $T$ and observed history law has the same weights, initial joint distributions and choice laws under one common permutation of the latent types. This defines identification as a predicate; it does not assert that every baseline model is identified.

## Expansion

Statement prerequisites:

None: the definition uses only standard probability and linear-algebra notation (random variables, conditional distributions and expectations, Euclidean vectors).

Proof prerequisites:

None: this page defines objects and states no result that needs a proof.

## Sources

- H. Kasahara and K. Shimotsu, "Nonparametric identification of finite mixture models of dynamic discrete choices", *Econometrica* 77(1):135–175, 2009, <https://doi.org/10.3982/ECTA6763>: Section 2, the definition of nonparametric identification, Assumption 1, equations (8)–(17).
