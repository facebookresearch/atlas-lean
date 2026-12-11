# Adapted norm and quadratic concavity

Let $\mathcal{E}$ be a [basic economy](basic-economy-with-a-vector-lattice-of-commodities.md) with social endowment $\bar e$, let $U : X_+ \to \mathbb{R}$, and let $\|\cdot\|$ be a norm on $X$.

If $U$ is Gateaux differentiable on $Y \subseteq X_+$, the norm is *adapted to $U$ on $Y$* if the topology it induces coincides with $\tau$ on the order interval $[0, \bar e]$ and there are constants $B$ and $C$ such that

$$|DU(x) \cdot z| \le B\|z\| \quad \text{for all } x \in Y,\ z \in X,$$

$$|DU(x) \cdot z - DU(y) \cdot z| \le C\|x - y\| \quad \text{for all } x, y \in Y,\ z \in [0, \bar e].$$

If $U$ is concave, it is *quadratically concave on $Y$ with respect to $\|\cdot\|$* if $U$ is Gateaux differentiable on $Y$ and there is a constant $K > 0$ such that

$$U(y) \le U(x) + DU(x) \cdot (y - x) - K\|y - x\|^2 \quad \text{for all } x, y \in Y.$$

## Depends on

- [Basic economy with a vector lattice of commodities](basic-economy-with-a-vector-lattice-of-commodities.md)

## Proof depends on

None.

## Sources

- C. Shannon and W. R. Zame, "Quadratic concavity and determinacy of equilibrium", *Econometrica*, 2002, <https://doi.org/10.1111/1468-0262.00298>: Section 3, the two definitions (adapted norm, quadratic concavity). Read from the working paper dated September 22, 1999, revised January 12, 2001, on the first author's university page; the published version is not held, and differences from it are unassessed.
