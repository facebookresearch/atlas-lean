# Yarotsky's optimal approximation of continuous functions by very deep ReLU networks

Very deep ReLU networks approximate continuous functions at rate given by the modulus of continuity at scale a power of the number of weights, with a sharp phase diagram relating this power to depth and to continuity of the weight assignment.

**Theorem (Yarotsky).** Let $\nu \ge 1$ and, for $f \in C([0,1]^\nu)$, let $\omega_f(\delta) = \max\{ |f(x) - f(y)| : x, y \in [0,1]^\nu, \|x - y\| \le \delta \}$. For $p > 0$, say that ReLU architectures $\eta_W$ with at most $W$ weights achieve rate $p$ if there are constants $a, c, W_0 > 0$ and, for every integer $W \ge W_0$ and every $f$, a weight assignment for $\eta_W$ whose network $\widetilde f_W$ satisfies

$$
\| f - \widetilde f_W \|_\infty \le a \, \omega_f\bigl( c W^{-p} \bigr) \qquad \text{for all } f \in C([0,1]^\nu).
$$

1. Rate $p = 1/\nu$ is achieved by architectures whose depth depends only on $\nu$, with hidden weights that do not depend on $f$ and output coefficients that depend linearly, hence continuously, on $f$.
2. No architectures achieve a rate $p > 2/\nu$.
3. No architectures achieve a rate $p > 1/\nu$ with weights that depend continuously on $f$ in the topology of $C([0,1]^\nu)$.
4. If architectures achieve a rate $p \in (1/\nu, 2/\nu]$, their depths satisfy $L \ge d \, W^{p\nu - 1} / \ln W$ for all sufficiently large $W$, with a constant $d > 0$ depending on $\nu$ and $p$.
5. For every $p \in (1/\nu, 2/\nu]$ some architectures with depth $L = O(W^{p\nu - 1})$ achieve rate $p$: for $p = 2/\nu$, narrow fully connected networks of constant width $2\nu + 10$ (so $L \asymp W$), and for $p \in (1/\nu, 2/\nu)$, stacked architectures whose fully connected part has width $3^\nu (2\nu + 10)$ and depth of order $W^{p\nu - 1}$.

The number $W$ is a budget because networks of a fixed width, as in item 5, don't exist for every exact number of weights. The weight assignments in item 5 necessarily depend discontinuously on $f$, by item 3.

## Expansion

Item 1 is piecewise-linear interpolation on a grid of spacing $W^{-1/\nu}$ by parallel spike blocks. Item 2 follows from the $O(W^2)$ bound on the VC dimension of ReLU networks with $W$ weights; item 3 from a nonlinear-width argument for continuous parameter selection; item 4 from depth-dependent VC bounds. Item 5 refines the interpolant by encoding the discrepancy on a finer grid into the bits of a few weights and decoding them with a deep narrow bit-extraction subnetwork. Pages needed: the VC-dimension bound for piecewise-linear networks, the continuous-selection lower bound, the bit-extraction network, and the two-scale interpolation construction.

## Depends on

- [Yarotsky's deep ReLU approximation of Sobolev functions](../universal-approximation-and-barron-theory/fixed-architecture-relu-bound-for-sobolev-functions.md)

## Proof depends on

- [Yarotsky's deep ReLU approximation of Sobolev functions](../universal-approximation-and-barron-theory/fixed-architecture-relu-bound-for-sobolev-functions.md)

## Sources

- D. Yarotsky, *Optimal approximation of continuous functions by very deep ReLU networks*, Proceedings of the 31st Conference on Learning Theory (COLT 2018), PMLR 75, 639-649, 2018; numbering of arXiv:1802.03620v2, Proposition 1 and Theorems 1 and 2. <https://arxiv.org/abs/1802.03620v2>
