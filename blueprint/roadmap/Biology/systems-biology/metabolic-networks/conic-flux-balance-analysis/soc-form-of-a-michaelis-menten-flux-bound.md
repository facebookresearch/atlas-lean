# SOC form of a Michaelis–Menten flux bound

This page asks how an upper bound on a reaction flux, given by Michaelis–Menten kinetics in one substrate concentration, can be written in the language of second-order cone (SOC) optimization, as used in conic models of metabolic networks.

**Kinetic flux bound.** In a metabolic network with fluxes $v$ and metabolite concentrations $z \ge 0$, let each reaction $i$ in a set $Q$ be limited by Michaelis–Menten kinetics in its substrate $z_{\sigma(i)}$, where $\sigma(i)$ is the index of the metabolite that is the substrate of reaction $i$. The reaction has maximal rate $V_i^{\max} > 0$ and Michaelis constant $K_i^m > 0$:

$$0 \le v_i \le \frac{V_i^{\max} z_{\sigma(i)}}{K_i^m + z_{\sigma(i)}} \qquad \text{(Equation 2)}.$$

Here $\|\cdot\|_2$ is the Euclidean norm, and a second-order cone constraint on a variable $x$ is a constraint of the form $\|Ax + b\|_2 \le c^\top x + d$.

**Theorem.** Writing $V = V_i^{\max}$, $K = K_i^m$, $z = z_{\sigma(i)}$ and $v = v_i$, for $z \ge 0$ and $v \ge 0$ the bound is equivalent to the hyperbolic constraint $VK \le (V - v)(K + z)$ with $V - v \ge 0$, i.e. to the second-order cone constraint

$$\left\| \begin{pmatrix} 2\sqrt{VK} \\ (V - v) - (K + z) \end{pmatrix} \right\|_2 \le (V - v) + (K + z),$$

which the paper writes in an equivalent rescaled form (Equation 4). The set of feasible $(v, z)$ is therefore convex, although the rate law is nonlinear.

## Depends on

- [Michaelis constant](../../enzyme-kinetics/michaelis-menten-kinetics-and-the-quasi-steady-s/michaelis-constant.md)

## Proof depends on

None.

## Expansion

Expanding $(V - v)(K + z) \ge VK$ gives $Vz \ge v(K + z)$, the Michaelis–Menten inequality, and the standard identity $x_1^2 \le x_2 x_3,\ x_2, x_3 \ge 0 \iff \|(2x_1, x_2 - x_3)\| \le x_2 + x_3$ turns it into a cone constraint. Convexity reflects that $z \mapsto Vz/(K+z)$ is concave, so its hypograph is convex.

## Sources

- J. A. Taylor, A. Rapaport, D. Dochain, "Convex representation of metabolic networks with Michaelis–Menten kinetics", Bulletin of Mathematical Biology 86 (2024) 65, Section 2, Equation (4), <https://doi.org/10.1007/s11538-024-01293-1> (PMC11052807).
