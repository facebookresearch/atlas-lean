# Affine loop nests and polyhedral iteration domains

In the polyhedral compilation model, each dynamic instance of a statement inside a static-control loop nest is represented as an integer point in a parametric bounded polytope ordered lexicographically by its enclosing loop indices.

Let $\vec{p} \in \mathbb{Z}^q$ be a vector of integer structure parameters (loop-invariant problem sizes). A *static-control affine loop nest* consists of a finite set of statements $\mathcal{S}$ where each statement $S \in \mathcal{S}$ is enclosed by $d_S \ge 1$ loops with iteration vector $\vec{i} = (i_1, \dots, i_{d_S})^\top \in \mathbb{Z}^{d_S}$, whose bounds and conditional guards are affine inequalities in $\vec{i}$ and $\vec{p}$.

**Iteration domain.** The *iteration domain* of statement $S$ is the integer polytope

$$
\mathcal{D}_S(\vec{p}) = \left\{ \vec{i} \in \mathbb{Z}^{d_S} : A_S \vec{i} + B_S \vec{p} + \vec{c}_S \ge \vec{0} \right\},
$$

assumed finite for each valid parameter vector $\vec{p}$, where $A_S \in \mathbb{Z}^{m_S \times d_S}$, $B_S \in \mathbb{Z}^{m_S \times q}$, and $\vec{c}_S \in \mathbb{Z}^{m_S}$.

**Affine access functions.** Every array read or write reference $r$ inside statement $S$ indexing a $k$-dimensional array $X$ is an affine map $f_r(\vec{i}, \vec{p}) = F_r \vec{i} + G_r \vec{p} + \vec{h}_r$ into $\mathbb{Z}^k$.

**Sequential execution order.** For two statement instances $(S, \vec{i})$ and $(T, \vec{j})$ sharing $d_{ST} \ge 0$ common outer loops, $(S, \vec{i})$ executes sequentially before $(T, \vec{j})$, written $(S, \vec{i}) \prec_{\mathrm{seq}} (T, \vec{j})$, if either the prefix $\vec{i}_{1..d_{ST}}$ strictly precedes $\vec{j}_{1..d_{ST}}$ lexicographically, or $\vec{i}_{1..d_{ST}} = \vec{j}_{1..d_{ST}}$ and $S$ textually precedes $T$ in the loop body.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Feautrier, "Dataflow Analysis of Array and Scalar References", *International Journal of Parallel Programming* 20(1):23–53, 1991, [doi:10.1007/BF01407931](https://doi.org/10.1007/BF01407931), Section 2.
- R. Allen and K. Kennedy, *Optimizing Compilers for Modern Architectures*, Morgan Kaufmann, 2001, Chapter 2.
