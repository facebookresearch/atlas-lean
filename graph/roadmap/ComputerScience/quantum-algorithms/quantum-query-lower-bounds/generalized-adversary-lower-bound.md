# Generalized adversary lower bound

Let $f : D \to \{0,1\}$ with $D \subseteq \{0,1\}^N$, and let $\Gamma$ be a nonzero [adversary matrix](../adversary-output-condition/is-adversary-matrix.md) for $f$: a real symmetric matrix indexed by $D$ with $\Gamma[x,y] = 0$ whenever $f(x) = f(y)$. For $i \in [N]$ let $\Gamma_i = \Gamma \circ D_i$ be the matrix obtained from $\Gamma$ by setting $\Gamma[x,y]$ to $0$ whenever $x_i = y_i$, where $D_i[x,y] = 1$ if $x_i \ne y_i$ and $0$ otherwise and $\circ$ is the entrywise product. Then for every $0 \le \varepsilon < 1/2$, every [quantum query algorithm](query-algorithm.md) that [computes $f$ with error at most $\varepsilon$](computes-within.md) on every input of $D$ makes at least

$$\Big(\frac12 - \sqrt{\varepsilon(1-\varepsilon)}\Big)\,\frac{\|\Gamma\|}{\max_{i \in [N]} \|\Gamma_i\|}$$

queries to the input through the [bit oracle](bit-oracle.md), where $\|\cdot\|$ is the operator norm; the denominator is positive because $\Gamma \ne 0$ and two inputs with different values differ in some bit. In particular, for a fixed error bound $\varepsilon < 1/2$ the number of queries is $\Omega(\|\Gamma\|/\max_i \|\Gamma_i\|)$.

## Proof

Let $A = U_T O_x U_{T-1} \cdots U_1 O_x U_0$ be a $T$-query algorithm with initial state $|0^m\rangle$, let $|\psi_x^t\rangle$ be its state after $U_t$ on input $x$, and for a unit vector $\alpha$ of weights on $D$ put $S_t = \sum_{x,y \in D} \Gamma_{xy}\,\alpha_x^* \alpha_y\,\langle \psi_x^t | \psi_y^t\rangle$. At $t = 0$ the inner products are all $1$, so choosing $\alpha$ to be an eigenvector of $\Gamma$ for an eigenvalue of largest absolute value gives $|S_0| = \|\Gamma\|$. At $t = T$ the final states must distinguish inputs with different function values with error at most $\varepsilon$, which gives $|S_T| \le 2\sqrt{\varepsilon(1-\varepsilon)}\,\|\Gamma\|$ (the operator-norm output condition). One query changes the progress measure by at most $2\max_i\|\Gamma_i\|$, that is, $|S_t - S_{t+1}| \le 2\max_i \|\Gamma_i\|$ for $t < T$. Hence $(1 - 2\sqrt{\varepsilon(1-\varepsilon)})\|\Gamma\| \le |S_0| - |S_T| \le \sum_{t<T} |S_t - S_{t+1}| \le 2T\max_i\|\Gamma_i\|$, which is the bound.

## Depends on

- [Adversary matrix](../adversary-output-condition/is-adversary-matrix.md)
- [Query algorithm](query-algorithm.md)
- [Bounded-error computation](computes-within.md)
- [Bit oracle](bit-oracle.md)

## Proof depends on

- [Operator-norm adversary output condition](../adversary-output-condition/norm-hadamard-gram-matrix-le.md)

## Sources

- R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, §12.1: the progress measure, Claim 1 and Claim 2 (the latter proved there in Exercise 3) and Theorem 2 (due to Høyer, Lee and Špalek). <https://arxiv.org/pdf/1907.09415v6>
