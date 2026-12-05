# The coefficient series space

Let $(a_j)_{j\ge1}$ be unit vectors in a real or complex Banach space $E$. Define $S_k\eta=\sum_{j=1}^k\eta_ja_j$ for a scalar sequence $\eta$. Let $F_a$ consist of the sequences for which $(S_k\eta)$ converges in $E$, with norm $\|\eta\|_{F_a}=\sup_k\|S_k\eta\|$. This is a normed scalar sequence space. The vectors may repeat or be dependent: unlike the [coefficient space of a Schauder basis](../../../schauder-bases/coefficient-space/convergent-coefficient-space.md), this construction does not assume unique expansions in the ambient space. Absolute convergence is not required.

## Construction

Convergent partial sums are bounded. Addition and scalar multiplication preserve convergence. If every partial sum is zero, each difference $\eta_ja_j$ is zero, hence each coefficient is zero because $a_j\ne0$. The norm axioms follow from finite partial sums.

## Depends on

- [Real and complex Banach-space conventions](../../../../normed-spaces/real-or-complex-banach-space.md)

## Sources

- J. Mujica and D. M. Vieira, Schauder bases and the bounded approximation property in separable Banach spaces, Studia Mathematica 196(1) (2010), 1–12 — [source edition](https://doi.org/10.4064/sm196-1-1), Coefficient space and norm, printed p. 5.
