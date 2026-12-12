# Model-independent arbitrage with traded options

Fix a horizon $T \in \mathbb N$ and an initial price $S_0 > 0$. Paths are points $x = (x_1, \dots, x_T)$ of $\mathbb R_+^T = [0, \infty)^T$, the risky asset is the canonical process $S_t(x) = x_t$ with $x_0 := S_0$, and the riskless asset is constant $1$. Options with Borel payoff functions $\varphi_i : \mathbb R_+^T \to \mathbb R$, $i \in I$, for an arbitrary index set $I$, can be bought at time $0$ at price $0$; an option that can be bought and sold appears as both $\varphi$ and $-\varphi$.

- The *admissible measures* are the probability measures $\pi$ on $\mathbb R_+^T$ with $\int \varphi_i\,d\pi \le 0$ for all $i \in I$; their set is $\mathcal P_{(\varphi_i)}$. Every payoff integral is taken to be finite: $\int |\varphi_i|\,d\pi < \infty$ for all $i \in I$.
- A *martingale measure* is a probability measure on $\mathbb R_+^T$ under which every $S_t$ has finite first moment and $(S_t)_{t=0}^T$ is a martingale in its natural filtration; their set is $\mathcal M$, and $\mathcal M_{(\varphi_i)} = \mathcal P_{(\varphi_i)} \cap \mathcal M$.
- A *trading strategy* $\Delta = (\Delta_t)_{t=0}^{T-1}$ consists of Borel functions $\Delta_t : \mathbb R_+^t \to \mathbb R$ ($\Delta_0$ a constant). Its gains are

    $$(\Delta \cdot x)_T = \sum_{t=0}^{T-1} \Delta_t(x_1, \dots, x_t)(x_{t+1} - x_t),$$

    and the set of trading strategies is $\mathcal H$.

- There is *model-independent arbitrage* if there are $\Delta \in \mathcal H$, constants $a_1, \dots, a_N \ge 0$ and indices $i_1, \dots, i_N \in I$ such that $\sum_{n=1}^N a_n \varphi_{i_n}(x) + (\Delta \cdot x)_T > 0$ for every $x \in \mathbb R_+^T$.
- For a convex function $g : \mathbb R_+ \to \mathbb R$ with $g(y)/y \to \infty$ as $y \to \infty$, a trading strategy is *$g$-admissible* if every $\Delta_t$ is continuous and there is a constant $c$ with

    $$|\Delta_t(x_1, \dots, x_t)(x_{t+1} - x_t)| \le c \max\Big(1, \sum_{s=1}^{t+1} g(x_s)\Big)$$

    for all $t$ and $x$; their set is $\mathcal H_g$.

## Sources

- B. Acciaio, M. Beiglböck, F. Penkner and W. Schachermayer, "A model-free version of the fundamental theorem of asset pricing and the super-replication theorem", *Mathematical Finance* 26(2):233–251, 2016, <https://doi.org/10.1111/mafi.12060>, read from the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file RFTAP_CORR_18_03.pdf): Section 1, (1.1), Definition 1.1, (1.2) and Definition 1.2; Section 2, Definition 2.2.
