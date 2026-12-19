# Output reachability and unidentifiable rates

**Theorem (Meshkat and Shiu, §5, Table 5, first row, p. 7).** Let $G$ be a finite simple directed graph without self-loops on compartments $1,\ldots,n$. Let $I$, $O$, and $L$ be its sets of input, output, and leak compartments, with $I$ and $O$ nonempty. The output compartments are exactly the measured compartments. The unknown parameters are the constant rate $a_{ij}$ for each edge $j\to i$ and the constant leak rate $a_{0i}$ for each $i\in L$. Set $a_{0i}=0$ for $i\notin L$. With compartment states $x_i(t)$, the model is

$$
\dot x_i(t)=\sum_{j:\,j\to i}a_{ij}x_j(t)-\left(a_{0i}+\sum_{k:\,i\to k}a_{ki}\right)x_i(t)+u_i(t),\qquad y_i(t)=x_i(t)\quad(i\in O).
$$

The state equation holds at every compartment. The inputs $u_i(t)$ enter with coefficient one at $i\in I$ and are zero elsewhere. The data consist of noiseless measurements of the inputs and outputs for generic rates, generic input functions, and a generic initial state $x(0)$ that is not supplied separately.

Let $j$ be a compartment from which no directed path reaches any vertex of $O$, counting a measured compartment as reaching itself. If $j\in L$, then $a_{0j}$ is structurally unidentifiable. For every edge $j\to \ell$, the rate $a_{\ell j}$ is also structurally unidentifiable. In each case the data do not restrict the rate to finitely many possibilities.

## Sources

- N. Meshkat and A. Shiu, “Structural identifiability of compartmental models: recent progress and future directions,” *Current Opinion in Systems Biology* (2025), arXiv:2507.04496v1. Model and data conventions: §2.1 and Example 2.1, Eq. (2) (p. 2), and §2.2 (pp. 2–3). Result: §5, Table 5, first row (p. 7), citing Gross et al. [21], Corollary 3.14. <https://arxiv.org/abs/2507.04496>
