# Phase transitions of convex programs governed by statistical dimension

A convex recovery program with Gaussian measurements succeeds with high probability when the number of measurements exceeds the statistical dimension of the descent cone by $O(\sqrt{d})$ and fails when it falls short by as much.

Let $f : \mathbb{R}^d \to \mathbb{R} \cup \{+\infty\}$ be proper convex and $x_0 \in \operatorname{dom}f$. The descent cone is $\mathcal{D}(f, x_0) = \bigcup_{\tau > 0}\{u : f(x_0 + \tau u) \le f(x_0)\}$ and its closure $\overline{\mathcal{D}}$ is a closed convex cone. For a closed convex cone $C$, the statistical dimension is $\delta(C) = \mathbb{E}\|\Pi_C(g)\|_2^2$ for $g \sim N(0, I_d)$, and we write $\delta(f, x_0) = \delta(\overline{\mathcal{D}}(f, x_0))$. Let $A \in \mathbb{R}^{m \times d}$ have i.i.d. standard Gaussian entries; $x_0$ is the unique minimizer of $f(x)$ subject to $Ax = Ax_0$ if and only if $\operatorname{null}(A) \cap \mathcal{D}(f, x_0) = \{0\}$.

**Theorem (Amelunxen-Lotz-McCoy-Tropp).** For $\eta \in (0,1)$ let $a_\eta = \sqrt{8\log(4/\eta)}$. (i) If $m \ge \delta(f, x_0) + a_\eta\sqrt d$, then $\operatorname{null}(A) \cap \overline{\mathcal{D}} = \{0\}$, and hence $x_0$ is the unique minimizer, with probability at least $1 - \eta$. (ii) If the descent cone is closed (for example when $f$ is polyhedral, such as the $\ell_1$ norm) and $m \le \delta(f, x_0) - a_\eta\sqrt d$, then $x_0$ is the unique minimizer with probability at most $\eta$. The approximate kinematic formula behind (i)-(ii) also gives phase transitions for demixing two structured signals under a random rotation, stated separately in the source; for the $\ell_1$ norm, $\delta$ reproduces the Donoho-Tanner weak threshold asymptotically.

## Expansion

Success is the event that the random subspace $\ker A$ meets $\mathcal{D}$ only at the origin; the approximate kinematic formula of conic integral geometry states that a random subspace of codimension $m$ meets a cone $C$ nontrivially with probability given by a tail of the conic intrinsic volumes of $C$. The intrinsic volumes form a distribution with mean $\delta(C)$ that concentrates with fluctuations $O(\sqrt{d})$, which yields the sharp transition. A good expansion adds pages for conic intrinsic volumes, the kinematic formula and their concentration.

## Depends on

- [Atomic norm recovery with Gaussian-width sample complexity](convex-geometry-linear-inverse-problems.md)
- [Gordon's escape-through-a-mesh inequality](../../../../../StatisticalMechanics/spin-glasses/gaussian-comparison-and-cgmt/gordon-escape-through-a-mesh.md)

## Proof depends on

- [Atomic norm recovery with Gaussian-width sample complexity](convex-geometry-linear-inverse-problems.md)
- [Gordon's escape-through-a-mesh inequality](../../../../../StatisticalMechanics/spin-glasses/gaussian-comparison-and-cgmt/gordon-escape-through-a-mesh.md)

## Sources

- Dennis Amelunxen, Martin Lotz, Michael B. McCoy, Joel A. Tropp, *Living on the edge: phase transitions in convex programs with random data*, Information and Inference 3(3) (2014), Theorem II and Sections 5-7 (phase transitions via the approximate kinematic formula). <https://doi.org/10.1093/imaiai/iau005>
