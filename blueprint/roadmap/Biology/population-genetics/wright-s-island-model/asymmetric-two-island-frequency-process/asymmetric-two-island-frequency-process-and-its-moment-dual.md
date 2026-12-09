# Asymmetric two-island frequency process and its moment dual

**Setting.** Two types $\mathbf{x}, \mathbf{y}$ live on two islands $i = 1, 2$ (for example active and dormant individuals). The total mass of each type evolves as a two-type Feller diffusion with immigration: on island $i$, type $\mathbf{x}$ has branching variance $c_i^X$ (the mass solves $dX^i_t = (\beta^X_i + (B^X X_t)_i)\,dt + \sqrt{c^X_i X^i_t}\,dW^{X,i}_t$, so $d\langle X^i\rangle_t = c^X_i X^i_t\,dt$), immigration rate $\beta_i^X \ge 0$, and drift matrix $(B^X_{ij})$ whose off-diagonal entries move mass between islands; similarly for $\mathbf{y}$. Condition the total size of island $i$ to be the constant $z_i > 0$ (culling at a dense set of random times, see Result 2). The frequency $R^i_t$ of type $\mathbf{x}$ on island $i$ then solves

$$
dR^i_t = b^i(\mathbf{R}_t)\,dt + \sqrt{\frac{c_i^X}{z_i} R^i_t (1 - R^i_t)^2 + \frac{c_i^Y}{z_i} (R^i_t)^2 (1 - R^i_t)}\; dW^i_t,
$$

with, for island $1$ (island $2$ is symmetric),

$$
b^1(\mathbf{r}) = (B^X_{11} - B^Y_{11}) r_1 (1 - r_1) + \frac{z_2}{z_1}\bigl(B^X_{12} (1 - r_1) r_2 - B^Y_{12} r_1 (1 - r_2)\bigr) - \frac{1}{z_1}(c_1^X - c_1^Y) r_1 (1 - r_1) + \frac{\beta_1^X}{z_1}(1 - r_1) - \frac{\beta_1^Y}{z_1} r_1 .
$$

**Results.**

1. *(Well-posedness.)* The SDE has a unique strong solution staying in $[0,1]^2$, Lipschitz in its initial condition in $L^1$; it is a Feller process with the corresponding second-order generator.
2. *(Culling limit.)* For each $n$, let $\mathbf{R}^{(\mathbf{z},n)}$ be the pure-jump (pseudo-Poisson) Markov process that jumps at the points of a rate-$n$ Poisson process (i.i.d. $\mathrm{Exp}(n)$ inter-jump times), each jump moving the frequency vector to the frequencies of the two-type Feller diffusions with immigration run for time $1/n$ (stopped at the boundary time $\tau$) from frequencies $\mathbf{R}$ and island sizes reset to $\mathbf{z}$. Then $\mathbf{R}^{(\mathbf{z},n)}$ converges weakly in $\mathbb{D}([0,T], [0,1]^2)$ to $\mathbf{R}$ as $n \to \infty$.
3. *(Moment duality.)* If the transition rates $q^{\mathbf{z}}$ of the associated block-counting chain on $\mathbb{N}_0^2 \cup \{\Delta\}$ are nonnegative, then for all $\mathbf{r} \in [0,1]^2$, $\mathbf{n} \in \mathbb{N}_0^2 \cup \{\Delta\}$ and $t > 0$,

    $$
    \mathbb{E}\bigl[(R^1_t)^{n_1} (R^2_t)^{n_2}\bigr] = \mathbb{E}\bigl[r_1^{N^1_t}\, r_2^{N^2_t}\bigr],
    $$

    where $(N^1, N^2)$ counts lineages on each island in a [structured coalescent](../../../coalescent-theory/structured-and-spatial-coalescents/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md) with migration and coalescence, extended by killing (absorption in the cemetery $\Delta$, read as value $0$) or branching driven by immigration and selection.

4. *(Large islands.)* As $z_1 = z_2 = z \to \infty$, $\mathbb{E}\sup_{t \le T} \|\mathbf{R}^{(z)}_t - \mathbf{R}^{(\infty)}_t\|^p \to 0$ for every $p > 1$, where $\mathbf{R}^{(\infty)}$ solves the deterministic ODE with the $1/z$ terms removed, and $\sqrt{z}(\mathbf{R}^{(z)} - \mathbf{R}^{(\infty)})$ converges weakly in $\mathbb{C}([0,T], \mathbb{R}^2)$ to the unique strong solution of a linear Gaussian SDE (a time-inhomogeneous Ornstein–Uhlenbeck process).

## Depends on

- [Structured coalescent for n lineages with a general migration matrix](../../../coalescent-theory/structured-and-spatial-coalescents/structured-coalescent/structured-coalescent-for-n-lineages-with-a-gene.md)

## Expansion

Fixing island sizes turns ratio dynamics of branching masses into a Wright–Fisher-type diffusion: Itô's formula on $X/(X + Y)$ gives the asymmetric noise $c^X r(1-r)^2 + c^Y r^2 (1-r)$, which collapses to the Wright–Fisher term $c\,r(1-r)$ when $c^X = c^Y$, and the difference $c^X - c^Y$ appears as an effective selection term.

**Correction to the printed drift.** Equations (1.4)–(1.5) of the preprint print the variance term of the drift as "$-\frac{2}{z_1}(c^X_1 - c^Y_1)x_1(1 - x_1)$" (and the same with $z_2$ on island 2), next to the noise coefficient $\sqrt{\frac{c^X_i}{z_i}R^i(1-R^i)^2 + \frac{c^Y_i}{z_i}(R^i)^2(1-R^i)}$ of Equation (1.3). With the preprint's own normalization (1.1)–(1.2), $d\langle X^i\rangle = c^X_i X^i\,dt$ and $d\langle Y^i\rangle = c^Y_i Y^i\,dt$, Itô's formula for $R = X/(X+Y)$ with $S = X + Y$ gives exactly that noise and the second-order drift

$$
\frac{X}{S^3}\,d\langle S\rangle - \frac{1}{S^2}\,d\langle X, S\rangle = \frac{X}{S^3}\bigl(c^X X + c^Y Y - c^X S\bigr)\,dt = -\frac{XY}{S^3}\,(c^X - c^Y)\,dt,
$$

which at $S = z$, $X = rz$ equals $-\frac{1}{z}(c^X - c^Y)\,r(1-r)\,dt$, half of the printed coefficient. The page uses the coefficient $1/z_i$, so that drift and noise come from the same branching mechanism. The preprint's generators are written in the other Feller normalization ($c\,x\,\partial^2$, i.e. noise $\sqrt{2cX}\,dW$): its Lemma 2.1 generator (A.3)–(A.5), the generator (3.2) of Proposition 3.2 (second-order part $\frac{c^X_1}{z_1}\bigl(r_1(1-r_1)^2\partial^2_{11} f - 2r_1(1-r_1)\partial_1 f\bigr)$) and the dual rates (1.6) (every variance term carries $2/z_i$) all describe the page's process with each $c^X_i, c^Y_i$ replaced by $2c^X_i, 2c^Y_i$. So the printed (1.3)–(1.5) mix the two normalizations, and for the page's SDE the dual chain of Result 3 is the chain (1.6) with every $c^X_i, c^Y_i$ replaced by $c^X_i/2, c^Y_i/2$ (in particular the printed $s_i = (B^Y_{ii} - B^X_{ii}) + \frac{2}{z_i}(c^X_i - c^Y_i)$ becomes $(B^Y_{ii} - B^X_{ii}) + \frac{1}{z_i}(c^X_i - c^Y_i)$, and the nonnegativity hypothesis of Result 3 is read for these rates). The published *Journal of Applied Probability* version could not be retrieved (the publisher PDF endpoint returned an HTML page) to check whether it fixes the slip. When $c^X_i = c^Y_i$ the term vanishes, so the two-island and seed-bank special cases are unaffected.

## Sources

- María Emilia Caballero, Adrián González Casanova and José Luis Pérez, "Two-type branching processes with immigration, and the structured coalescents", *Journal of Applied Probability* 63 (2026), 32–60, <https://doi.org/10.1017/jpr.2025.29>. Numbering as in the preprint arXiv:2109.07645v2, <https://arxiv.org/abs/2109.07645v2>: Equations (1.1)–(1.5) and (3.1)–(3.4), Propositions 3.1–3.2, Theorems 3.1, 4.1, 5.1 and 5.2; the culling construction (rate-$n$ exponential jump times) is in Section 3.1.
