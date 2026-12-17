# Alon–Naor approximation of the cut norm via Grothendieck

Alon and Naor gave a polynomial-time algorithm that approximates the cut norm of a real matrix within a constant factor: by rounding a semidefinite relaxation with techniques from proofs of Grothendieck's inequality it finds row and column sets capturing more than $0.56$ of the cut norm in expectation.

**Theorem (Alon and Naor, 2006).** For a real matrix $A = (a_{ij})_{i \in R, j \in S}$ with finite nonempty index sets $R$ and $S$, the *cut norm* is

$$
\|A\|_{C} = \max_{I \subseteq R,\ J \subseteq S} \Bigl| \sum_{i \in I,\, j \in J} a_{ij} \Bigr| .
$$

There is an absolute constant $\rho > 0.56$ and a randomized algorithm, running in time polynomial in the encoding length of $A$ for matrices with rational entries, that outputs sets $I \subseteq R$ and $J \subseteq S$ with

$$
\mathbb{E}\, \Bigl| \sum_{i \in I,\, j \in J} a_{ij} \Bigr| \ge \rho\, \|A\|_{C} .
$$

There is also a deterministic polynomial-time algorithm that outputs $I, J$ with $\bigl|\sum_{i \in I, j \in J} a_{ij}\bigr| \ge \rho_0 \|A\|_C$ for a smaller absolute constant $\rho_0 > 0$. In contrast, the source shows that computing $\|A\|_C$ exactly is MAX SNP hard.

## Expansion

First reduce to the $\infty \to 1$ norm $\|B\|_{\infty \to 1} = \max_{x, y \in \{\pm 1\}} \sum_{i,j} b_{ij} x_i y_j$: appending a row and a column so that all row and column sums vanish gives a matrix $B$ with $\|B\|_{\infty \to 1} = 4 \|A\|_C$, and from a good sign pair $(x, y)$ one of four sign-pattern rectangles recovers a good pair $(I, J)$. The semidefinite relaxation replaces $x_i, y_j$ by unit vectors $u_i, v_j$ and maximizes $\sum b_{ij} \langle u_i, v_j \rangle$; it is solvable to any fixed accuracy in polynomial time, and Grothendieck's inequality says its value is at most $K_G \|B\|_{\infty \to 1}$. The rounding follows Krivine's proof: map the vectors by a nonlinear transformation so that random-hyperplane signs satisfy $\mathbb{E}[\operatorname{sign}\langle u_i', g\rangle \operatorname{sign}\langle v_j', g\rangle] = c \langle u_i, v_j \rangle$ with $c = 2\ln(1+\sqrt{2})/\pi$, giving expected value at least $c$ times the SDP value, about $0.5611$; the deterministic variant rounds via a simpler argument with a worse constant.

A formalization needs the reduction from cut norm to the $\infty \to 1$ norm, the SDP relaxation and its approximate solvability, Grothendieck's inequality in Krivine's constructive form, and the random hyperplane identity $\Pr[\operatorname{sign}\langle u, g\rangle \ne \operatorname{sign}\langle v, g\rangle] = \arccos\langle u,v\rangle/\pi$.

Key unstated prerequisites needed before this node is ready for formalization:

- Reduction lemma: for a matrix $B$ with all row and column sums zero, $\|B\|_{\infty \to 1} = 4\|B\|_{C}$, and appending one row and one column turns $A$ into such a $B$ with $\|B\|_C = \|A\|_C$.
- Polynomial-time approximate solution of the semidefinite relaxation $\max \sum_{i,j} b_{ij}\langle u_i, v_j\rangle$ over unit vectors.
- Krivine's constructive proof of Grothendieck's inequality, $K_G \le \pi/(2\ln(1+\sqrt{2}))$, including the vector transformation used for rounding.
- Random hyperplane lemma for the probability that two unit vectors receive different signs.

## Depends on

None.

## Proof depends on

- [Goemans–Williamson Lemma 3.2: probability that a random hyperplane separates two unit vectors](../measure-real-sign-ne.md)

## Sources

- N. Alon and A. Naor, "Approximating the cut-norm via Grothendieck's inequality", SIAM Journal on Computing 35(4) (2006), 787–803, [https://doi.org/10.1137/s0097539704441629](https://doi.org/10.1137/s0097539704441629) (main results, as stated in the abstract and introduction: MAX SNP hardness, a deterministic algorithm with a small constant, and a randomized algorithm of expected value greater than $0.56$ times the optimum).
