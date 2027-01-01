# Mooij-Kappen spectral-radius condition for convergence of the sum-product algorithm

If a matrix of interaction strengths over factor-to-variable messages has spectral radius below one, the sum-product update is a contraction in log-message space and converges to a unique fixed point.

**Theorem (Mooij–Kappen).** Let $p(x)\propto\prod_{I\in\mathcal F}\psi^I(x_{N_I})$ be a factor graph on finitely many finite variables with strictly positive factors, where $N_I$ is the set of variables of factor $I$ and $N_i$ the set of factors containing variable $i$. For $i\ne j$ in $N_I$, write $\psi^I_{\alpha\beta\gamma}=\psi^I(x_i=\alpha,x_j=\beta,x_{N_I\setminus\{i,j\}}=\gamma)$ and let

$$
N(\psi^I,i,j)=\sup_{\alpha\neq\alpha'}\ \sup_{\beta\neq\beta'}\ \sup_{\gamma,\gamma'}\ \tanh\Big(\frac14\log\frac{\psi^I_{\alpha\beta\gamma}\,\psi^I_{\alpha'\beta'\gamma'}}{\psi^I_{\alpha'\beta\gamma}\,\psi^I_{\alpha\beta'\gamma'}}\Big),
$$

with independent assignments $\gamma,\gamma'$ of the remaining variables, and $N(\psi^I,i,j)=0$ when $x_i$ or $x_j$ has only one value. Define the matrix $A$ indexed by factor-to-variable pairs $(I\to i)$ with

$$
A_{I\to i,\,J\to j}=\mathbf 1\{J\in N_j\setminus\{I\}\}\,\mathbf 1\{j\in N_I\setminus\{i\}\}\,N(\psi^I,i,j).
$$

If the spectral radius of $A$ is less than $1$, the parallel sum-product update has a unique fixed point and converges to it from every positive initialization, messages being considered up to normalization (equivalently in the quotient of log-messages by constants).

## Expansion

In log-message coordinates modulo additive constants, the derivative of the update from $J\to j$ to $I\to i$ is bounded by $N(\psi^I,i,j)$ uniformly, which yields a contraction for a maximum norm weighted by a positive vector $u$ with $Au\le\theta u$ for some $\theta<1$. Such a vector exists when the spectral radius of $A$ is below one, for example $u=\sum_k\theta^{-k}A^k\mathbf 1$ with $\theta$ above the spectral radius; a Perron vector can have zero entries, as for a nilpotent triangular $A$. A good expansion adds pages for the quotient log-message space, the cross-ratio bound $N$, and the contraction lemma for a weighted norm.

## Depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)

## Proof depends on

- [Belief propagation is exact on trees](../../probabilistic-graphical-models/variable-elimination-and-belief-propagation/sum-weight-mul-eq-belief.md)

## Sources

- J. M. Mooij, H. J. Kappen, *Sufficient conditions for convergence of the sum-product algorithm*, IEEE Transactions on Information Theory 53(12):4422-4437, 2007 (numbering as in arXiv:cs/0504030v2). Equations (45) and (47) and Theorem 4. <https://doi.org/10.1109/TIT.2007.909166>
