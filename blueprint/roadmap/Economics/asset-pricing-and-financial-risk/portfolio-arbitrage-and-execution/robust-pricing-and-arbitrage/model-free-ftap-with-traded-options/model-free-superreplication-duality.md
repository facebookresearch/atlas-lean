# Model-free superreplication duality

Let $(\varphi_i)_{i \in I}$, $g$ and $m$ be as in the [model-free fundamental theorem](model-free-fundamental-theorem-with-a-superlinear-option.md), and assume $\mathcal M_{(\varphi_i)} \ne \emptyset$. Let $\Phi : \mathbb R_+^T \to \mathbb R$ be continuous with $\Phi^+(x)/m(x) \to 0$ and $\Phi^-(x)/m(x)$ having a finite limit as $\|x\| \to \infty$. Then

$$\sup_{\pi \in \mathcal M_{(\varphi_i)}} \int \Phi\,d\pi = \inf\Big\{d \in \mathbb R : d + \sum_{n=1}^N a_n \varphi_{i_n} + (\Delta \cdot x)_T \ge \Phi \text{ for some } N,\ a_n \ge 0,\ i_n \in I,\ \Delta \in \mathcal H_g\Big\}.$$

## Depends on

- [Model-independent arbitrage with traded options](model-independent-arbitrage-with-traded-options.md)
- [Model-free fundamental theorem of asset pricing with a superlinear option](model-free-fundamental-theorem-with-a-superlinear-option.md)

## Proof depends on

- [Model-free fundamental theorem of asset pricing with a superlinear option](model-free-fundamental-theorem-with-a-superlinear-option.md)

## Proof

Write $p_M$ for the supremum and $p_R$ for the infimum.

*$p_M \le p_R$.* Let $\pi \in \mathcal M_{(\varphi_i)}$ and let $d + \sum_n a_n \varphi_{i_n} + (\Delta \cdot x)_T \ge \Phi$ with $\Delta \in \mathcal H_g$. Since $\int g(x_T)\,d\pi = \int \varphi_0\,d\pi \le 0$ and $g$ is convex, Jensen's inequality for the martingale $S$ gives $\int g(x_t)\,d\pi \le \int g(x_T)\,d\pi < \infty$ for every $t$, and $g$ is bounded below by an affine function while $S_t$ has finite first moment, so each $g(x_t)$ is $\pi$-integrable. The bound defining $g$-admissibility then makes each term $\Delta_t(x_1, \dots, x_t)(x_{t+1} - x_t)$ integrable, and conditioning on $(x_1, \dots, x_t)$ shows that its integral is $0$. Each $\varphi_{i_n}^+$ is at most a constant times $1 + m$ outside a compact set and continuous on it, so $\varphi_{i_n}^+$ is integrable and $\int \varphi_{i_n}\,d\pi \le 0$; likewise $\Phi^-$ is integrable. Integrating the superhedging inequality gives $\int \Phi\,d\pi \le d$.

*$p_R \le p_M$.* Suppose $p_M < p < p_R$ for some $p$. The function $\varphi = p - \Phi$ is continuous, and $\varphi^+/m$ has a finite limit and $\varphi^-/m \to 0$ because of the growth conditions on $\Phi$. Apply the fundamental theorem, in the equivalence of its statements 2 and 3, to the family $(\varphi_i)_{i \in I}$ together with $\varphi$, which still contains $\varphi_0$. If $\mathcal M_{(\varphi_i), \varphi} \ne \emptyset$, any of its elements is a $\pi \in \mathcal M_{(\varphi_i)}$ with $\int \Phi\,d\pi \ge p$, contradicting $p > p_M$. Otherwise there are $a_n \ge 0$, $b \ge 0$ and $\Delta \in \mathcal H_g$ with $\sum_n a_n \varphi_{i_n} + b\varphi + (\Delta \cdot x)_T > 0$ everywhere. Here $b > 0$, since otherwise this is an arbitrage with a $g$-admissible strategy for the original family, which the fundamental theorem excludes because $\mathcal M_{(\varphi_i)} \ne \emptyset$. Dividing by $b$ gives $p + \sum_n (a_n/b)\varphi_{i_n} + ((\Delta/b) \cdot x)_T > \Phi$, so $p_R \le p$, a contradiction.

## Sources

- B. Acciaio, M. Beiglböck, F. Penkner and W. Schachermayer, "A model-free version of the fundamental theorem of asset pricing and the super-replication theorem", *Mathematical Finance* 26(2):233–251, 2016, <https://doi.org/10.1111/mafi.12060>, read from the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file RFTAP_CORR_18_03.pdf): Section 1, Theorem 1.4; Section 3, the proof of Theorem 1.4 for continuous $\Phi$ satisfying (1.5) and (3.1), with $g$-admissible strategies in the dual problem.
