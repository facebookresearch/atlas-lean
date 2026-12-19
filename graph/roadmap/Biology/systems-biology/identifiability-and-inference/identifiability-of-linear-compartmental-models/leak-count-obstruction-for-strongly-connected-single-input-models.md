# Leak-count obstruction for strongly connected single-input models

**Theorem (Meshkat and Shiu, §5, Table 3, strongly connected row, p. 6).** Let $G$ be a finite simple directed graph without self-loops on compartments $1,\ldots,n$. Assume $G$ is strongly connected: every compartment can reach every other by a directed path. Let $I$, $O$, and $L$ be the sets of input, output, and leak compartments, with $|I|=1$ and $O$ nonempty. The unknown parameters are the constant rate $a_{ij}$ for each edge $j\to i$ and the constant leak rate $a_{0i}$ for each $i\in L$. Set $a_{0i}=0$ for $i\notin L$. With compartment states $x_i(t)$, the model is

$$
\dot x_i(t)=\sum_{j:\,j\to i}a_{ij}x_j(t)-\left(a_{0i}+\sum_{k:\,i\to k}a_{ki}\right)x_i(t)+u_i(t),\qquad y_i(t)=x_i(t)\quad(i\in O).
$$

The state equation holds at every compartment. The input enters with coefficient one at the unique vertex of $I$, and $u_i(t)=0$ elsewhere. The data consist of noiseless input and output measurements for generic rates, a generic input function, and a generic initial state $x(0)$ that is not supplied separately. Candidate parameter vectors can fit the data with different initial states.

If

$$
|L|>|I\cup O|,
$$

then the model is not generically locally structurally identifiable: the data do not determine the parameter vector up to finitely many possibilities. A compartment that is both an input and an output counts only once on the right-hand side.

## Sources

- N. Meshkat and A. Shiu, “Structural identifiability of compartmental models: recent progress and future directions,” *Current Opinion in Systems Biology* (2025), arXiv:2507.04496v1. Model and data conventions: §2.1 and Example 2.1, Eq. (2) (p. 2), and §2.2 (pp. 2–3). Result: §5, Table 3, strongly connected row (p. 6), citing Bortner and Meshkat [7], Theorem 6.1. <https://arxiv.org/abs/2507.04496>
