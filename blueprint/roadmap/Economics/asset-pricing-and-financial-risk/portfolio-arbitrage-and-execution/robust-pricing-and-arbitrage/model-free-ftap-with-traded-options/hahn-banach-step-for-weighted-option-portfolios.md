# Admissible measures for finitely many options with a superlinear weight

Let $g : \mathbb R_+ \to \mathbb R$ be convex with $g(y)/y \to \infty$ as $y \to \infty$, let $m(x) = \sum_{t=1}^T g(x_t)$ on $\mathbb R_+^T$, and let $\varphi_1, \dots, \varphi_N : \mathbb R_+^T \to \mathbb R$ be continuous functions such that, as $\|x\| \to \infty$, $\varphi_i^+(x)/m(x)$ has a finite limit and $\varphi_i^-(x)/m(x) \to 0$. Put $\varphi_{N+1} = m$ and $\bar m = \max(m, 1)$. In the notation of [model-independent arbitrage with traded options](model-independent-arbitrage-with-traded-options.md), the following are equivalent:

1. there is no $f = \sum_{n=1}^{N+1} a_n \varphi_n$ with all $a_n \ge 0$ and $f(x) > 0$ for every $x \in \mathbb R_+^T$;
2. there is no $f = \sum_{n=1}^{N+1} a_n \varphi_n$ with all $a_n \ge 0$ and $f(x) \ge \bar m(x)$ for every $x \in \mathbb R_+^T$;
3. the set $\mathcal P_{(\varphi_n)_{n \le N+1}}$ of admissible measures is nonempty.

## Depends on

- [Model-independent arbitrage with traded options](model-independent-arbitrage-with-traded-options.md)

## Proof depends on

- [Hahn–Banach separation of an open convex set from a disjoint convex set](../../../../../Analysis/banach-spaces/duality-and-weak-topologies/hahn-banach-theorem/hahn-banach-separation.md)

## Proof route

The substantive implication is from 2 to 3. On the Banach space of continuous functions $f$ with $\sup_x |f(x)| / \bar m(x) < \infty$, where $\bar m = m \vee 1$, multiplication by $1/\bar m$ is an isometry onto the bounded continuous functions, whose dual is the space of signed Radon measures on the Stone–Čech compactification of $\mathbb R_+^T$. Condition 2 says that the compact convex hull $K$ of $\varphi_1, \dots, \varphi_{N+1}$ misses the open cone of functions with $\inf_x f/\bar m > 0$. A separating functional is a positive measure $\mu = \mu_r + \mu_s$ with regular part $\mu_r$ on $\mathbb R_+^T$ and singular part $\mu_s$ on the remainder. Testing with $\varphi_{N+1} = m$ shows $\mu_r \ne 0$, and the condition $\varphi_n^-/m \to 0$ shows that $\mu_r$ alone still separates. Normalizing $\mu_r$ and changing density by $1/\bar m$ gives an admissible measure.

## Sources

- B. Acciaio, M. Beiglböck, F. Penkner and W. Schachermayer, "A model-free version of the fundamental theorem of asset pricing and the super-replication theorem", *Mathematical Finance* 26(2):233–251, 2016, <https://doi.org/10.1111/mafi.12060>, read from the copy that the second author links for this article on his publication page <https://www.mat.univie.ac.at/~mathias/> (file RFTAP_CORR_18_03.pdf): Section 2, Proposition 2.3 and its proof.
