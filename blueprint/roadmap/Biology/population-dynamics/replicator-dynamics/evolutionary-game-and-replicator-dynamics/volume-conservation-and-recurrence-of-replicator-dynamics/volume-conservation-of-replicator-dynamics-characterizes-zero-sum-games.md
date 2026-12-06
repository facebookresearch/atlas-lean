# Volume conservation of replicator dynamics characterizes zero-sum games

**Setting.** A graphical polymatrix game has players $i \in V$, each with actions $\{1, \dots, n_i\}$ and mixed strategies $x_i$ in the simplex $\Delta^{n_i - 1}$, and a bimatrix game $(A^{i,j}, A^{j,i})$ on every edge of a directed graph that may contain self-loops; the payoff of action $\alpha$ is $u_{i,\alpha}(x) = \sum_j (A^{i,j} x_j)_\alpha$ and $u_i(x) = x_i \cdot \sum_j A^{i,j} x_j$. A one-population evolutionary game with payoff matrix $A$ is the case of a single player with a self-loop. The game is zero-sum when the block matrix $A$ is antisymmetric; the self-loop ("diagonal") game of player $i$ is zero-sum when $A^{i,i}$ is antisymmetric. The replicator dynamics are

$$\dot x_{i,\alpha} = x_{i,\alpha}\bigl(u_{i,\alpha}(x) - u_i(x)\bigr).$$

On **cumulative-payoff space** $\prod_i \mathbb{R}^{n_i - 1}$, let $\mathbf f^{-1}(y)_{i,1} = 1/S(y_i)$ and $\mathbf f^{-1}(y)_{i,\alpha+1} = e^{y_{i,\alpha}}/S(y_i)$ with $S(y_i) = 1 + \sum_\alpha e^{y_{i,\alpha}}$, and let $v$ be the vector field $v_{i,\alpha}(y) = u_{i,\alpha+1} - u_{i,1}$ evaluated at $\mathbf f^{-1}(y)$. The game is *volume conservative* at $y$ when the divergence of $v$ vanishes at $y$, and volume conservative when it is so at every point; by Liouville's formula this is the infinitesimal form of preservation of Lebesgue volume by the flow $\psi$ of $v$.

Call a diagonal game *equivalent to zero-sum* if it is antisymmetric up to a matrix with constant columns, $\mathbf 1 (c_1, \dots, c_n)$.

**Theorem 2.** If every diagonal game is zero-sum, the flow $\psi$ in cumulative-payoff space preserves Lebesgue volume.

**Theorem 3.** For a one-population game with matrix $A$, if $\psi$ preserves volume at every point of some nonempty open set, then $A = B + \mathbf 1\,(A_{11}, \dots, A_{nn})$ with $B$ antisymmetric, so the game is equivalent to a zero-sum game.

**Theorem 4.** A polymatrix game with self-loops is volume conservative in cumulative-payoff space if and only if each of its diagonal games is equivalent to a zero-sum game. In particular, volume conservation on an open set forces volume conservation everywhere.

## Expansion

On the interior of the product simplex the log-ratio map $\mathbf f : x_i \mapsto \bigl(\ln(x_{i,2}/x_{i,1}), \dots, \ln(x_{i,n_i}/x_{i,1})\bigr)$ inverts $\mathbf f^{-1}$, and the source shows that it conjugates the replicator flow $\phi$ to $\psi$, $\psi^t = \mathbf f \circ \phi^t \circ \mathbf f^{-1}$. By Liouville's formula volume is conserved iff the divergence of the vector field vanishes. In cumulative-payoff space the divergence is $\sum_{i,\alpha} \partial \dot y_{i,\alpha}/\partial y_{i,\alpha}$, and a player's own coordinates enter its payoffs only through its self-loop game, so only the diagonal games contribute; for a one-population game the divergence is the polynomial

$$\sum_\alpha x_\alpha A_{\alpha\alpha} - \sum_{\alpha,\beta} x_\alpha x_\beta A_{\alpha\beta},$$

which is identically zero for antisymmetric $A$. Conversely, a polynomial vanishing on an open set vanishes identically; eliminating $x_n = 1 - \sum_{\alpha<n} x_\alpha$, the coefficient of $x_\alpha^2$ ($\alpha<n$) is $A_{\alpha n} + A_{n\alpha} - A_{\alpha\alpha} - A_{nn}$ (the source's proof of Theorem 3 prints the negative, $A_{\alpha\alpha} + A_{nn} - A_{\alpha n} - A_{n\alpha}$; expanding $-\sum_{\alpha,\beta}x_\alpha x_\beta A_{\alpha\beta}$ with $x_n=1-\sum_{\beta<n}x_\beta$ gives the sign used here, and the vanishing condition is the same), and its vanishing for all pairs is exactly the decomposition $A = B + \mathbf 1\,(A_{11}, \dots, A_{nn})$.

## Sources

- V. Boone, G. Piliouras, "From Darwin to Poincaré and von Neumann: recurrence and cycles in evolutionary and algorithmic game theory", in Web and Internet Economics (WINE 2019), LNCS 11920, Springer, 2019, pp. 85–99, <https://doi.org/10.1007/978-3-030-35389-6_7>; numbering as in arXiv:1910.01334, Section 3 (Theorems 2, 3 and 4) and Appendix A (divergence formula, Lemma 7), <https://doi.org/10.48550/arXiv.1910.01334>.
