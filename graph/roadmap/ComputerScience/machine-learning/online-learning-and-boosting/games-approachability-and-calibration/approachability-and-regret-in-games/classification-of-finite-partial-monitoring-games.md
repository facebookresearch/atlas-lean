# Classification theorem for finite partial-monitoring games

Every finite partial-monitoring game has minimax regret identically zero or of order sqrt n, n^{2/3} or n, according to whether it has no pair of neighbouring Pareto-optimal actions, is locally observable, is globally observable only, or neither.

**Theorem (classification of finite partial-monitoring games).** A finite partial-monitoring game $G = (L, \Phi)$ has a loss matrix $L \in [0, 1]^{k \times d}$, with rows $\ell_a$, and a signal matrix $\Phi \in \Sigma^{k \times d}$ over a finite alphabet $\Sigma$. In round $t \le n$ the environment fixes an outcome $i_t \in [d]$, the learner chooses an action $A_t \in [k]$ (possibly at random), suffers $L_{A_t i_t}$ and observes only $\Phi_{A_t i_t}$. Against outcome sequences chosen in advance by an adversary, the regret is

$$
R_n = \max_{a \in [k]} \mathbb{E}\Bigl[ \sum_{t=1}^{n} \bigl( L_{A_t i_t} - L_{a i_t} \bigr) \Bigr],
$$

and $R^*_n(G)$ is its minimax value. With $\mathcal{P}_{d-1}$ the probability simplex on $[d]$, the cell of action $a$ is $C_a = \{ u \in \mathcal{P}_{d-1} : \langle \ell_a - \ell_b, u \rangle \le 0 \text{ for all } b \}$. An action with $C_a = \emptyset$ is dominated; a non-dominated action is Pareto optimal if the affine hull of $C_a$ has dimension $d - 1$, and degenerate otherwise. Two Pareto-optimal actions $a, b$ are neighbours if $C_a \cap C_b$ has dimension $d - 2$; Pareto-optimal duplicates ($\ell_a = \ell_b$, so $C_a = C_b$) are therefore not neighbours. For neighbours $a, b$ let $N_{ab} = \{ c \in [k] : C_a \cap C_b \subseteq C_c \}$. With $S_c \in \{0, 1\}^{|\Sigma| \times d}$ the signal matrix of action $c$, $(S_c)_{\sigma i} = \mathbf{1}\{ \Phi_{c i} = \sigma \}$, a pair of neighbours is globally observable if

$$
\ell_a - \ell_b \in \operatorname{span}\bigl\{ \text{rows of } S_c : c \in [k] \bigr\},
$$

and locally observable if the same holds using only the rows of $S_c$ for $c \in N_{ab}$. The game is locally (globally) observable if every pair of neighbours is. Then, with constants depending on $G$,

$$
R^*_n(G) = 0 \ \text{if } G \text{ has no pair of neighbours}, \qquad R^*_n(G) = \Theta(n^{1/2}), \qquad R^*_n(G) = \Theta(n^{2/3}), \qquad R^*_n(G) = \Omega(n)
$$

in the remaining cases, respectively when $G$ has neighbours and is locally observable, when it is globally but not locally observable, and when it is not globally observable. In the first case some action $a$ has $C_a = \mathcal{P}_{d-1}$, and always playing it has zero regret; for instance, with $d = 2$, $\ell_a = (0, 0)$ and $\ell_b = (0, 1)$, the action $b$ is degenerate, there are no neighbours, and $R^*_n = 0$.

## Expansion

Global observability is equivalent to the existence of an unbiased estimator $f(A, \sigma)/p_A$ of $L_{a i} - L_{b i}$ for every outcome $i$ from the learner's own feedback, which is the span condition; local observability asks for such an estimator supported on $N_{ab}$. The Pareto-optimal actions with their neighbour relation form a connected graph whose cells cover the simplex, which reduces the problem to estimating loss differences along its edges. Upper bounds come from exploration-by-optimization or elimination algorithms; lower bounds use change-of-measure arguments with outcome distributions near cell boundaries, and in the last class the learner cannot distinguish two distributions with different optimal actions. Pages needed: the cell decomposition, Pareto-optimal and degenerate actions and the neighbour relation, local and global observability via signal matrices, the estimation lemma, the upper-bound algorithms and the lower bounds for each class.

## Depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../prediction-with-expert-advice/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Proof depends on

- [Exp3 with uniform mixing: weak regret $(e-1)\gamma G_{\max} + K \ln K/\gamma$](../../prediction-with-expert-advice/regret-in-the-experts-setting/exp3-gamma-weak-regret.md)

## Sources

- G. Bartok, D. P. Foster, D. Pal, A. Rakhlin and C. Szepesvari, *Partial monitoring - classification, regret bounds, and algorithms*, Mathematics of Operations Research 39(4), 967-997, 2014, main classification theorem. <https://doi.org/10.1287/moor.2014.0663>
- T. Lattimore and C. Szepesvári, *Bandit Algorithms*, Cambridge University Press, 2020, Theorem 37.11, with the definitions of Sections 37.2 and 37.4. <https://doi.org/10.1017/9781108571401>
