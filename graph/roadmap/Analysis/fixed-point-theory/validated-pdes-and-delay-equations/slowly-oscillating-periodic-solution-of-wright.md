# Slowly oscillating periodic solution of Wright's equation

A slowly oscillating periodic solution of Wright's delay equation is a periodic solution that, after a time shift, is positive on an interval of length greater than the delay and then negative on another interval of length greater than the delay, these two intervals making up one minimal period.

**Definition (Lessard, Definition 1.1; Jaquette–Lessard–Mischaikow, Definition 1.1).** Fix $\alpha > 0$ and consider Wright's equation

$$
y'(t) = -\alpha \, y(t - 1) \, [1 + y(t)] .
$$

A **slowly oscillating periodic solution** (SOPS) is a continuously differentiable $y : \mathbb R \to \mathbb R$ satisfying this equation for every $t \in \mathbb R$, for which there are numbers $q > 1$ and $p > q + 1$ and a shift $t_0 \in \mathbb R$ such that $z(t) := y(t + t_0)$ satisfies

$$
z(t) > 0 \text{ for } t \in (0, q), \qquad z(t) < 0 \text{ for } t \in (q, p), \qquad z(t + p) = z(t) \text{ for all } t \in \mathbb R,
$$

and $p$ is the minimal period of $y$. Equivalently, writing $\bar q := p - q$, both sign intervals have length greater than the delay $1$: $q > 1$ and $\bar q > 1$. Two SOPS that differ by a time translation are counted as the same SOPS when uniqueness is discussed.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Jones proved in 1962 that a SOPS exists for every $\alpha > \pi/2$ and conjectured, on numerical evidence, that it is unique up to time translation for every $\alpha > \pi/2$ (Jones' conjecture, Lessard Conjecture 1.2; Jaquette–Lessard–Mischaikow Conjecture 1.2); the sources credit these results to Jones. At $\alpha = \pi/2$ a supercritical Hopf bifurcation creates a branch $F_0$ of SOPS from the zero solution, and for $\alpha \ge 5.67$ the SOPS is unique by work of Xie, as Jaquette–Lessard–Mischaikow recount (Lessard states it for $\alpha > 5.67$). Van den Berg and Jaquette (Definition 1.2) use the same notion with the sign intervals $(-t_-, 0)$ and $(0, t_+)$, $t_\pm > 1$.

## Sources

- J.-P. Lessard, *Recent advances about the uniqueness of the slowly oscillating periodic solutions of Wright's equation*, J. Differential Equations 248(5) (2010), 992–1016; locators as in the undated [author copy](https://www.math.mcgill.ca/jplessard/papers/wright.pdf) read: Section 1, Eq. (1), Definition 1.1 and Conjecture 1.2.
- J. Jaquette, J.-P. Lessard, and K. Mischaikow, *Stability and uniqueness of slowly oscillating periodic solutions to Wright's equation*, J. Differential Equations 263(11) (2017), 7263–7286; locators as in the [author copy](https://www.math.mcgill.ca/jplessard/papers/wright2.pdf) dated May 4, 2017: Section 1, Eq. (1), Definition 1.1 and Conjecture 1.2.
- J. B. van den Berg and J. Jaquette, *A proof of Wright's conjecture*, J. Differential Equations 264(12) (2018), 7412–7462; locators as in the author copy [arXiv:1704.00029v1](https://arxiv.org/abs/1704.00029v1), dated March 31, 2017: Section 1, Definition 1.2.
