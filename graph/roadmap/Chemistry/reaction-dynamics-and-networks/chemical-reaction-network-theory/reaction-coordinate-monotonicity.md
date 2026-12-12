# Angeli–De Leenheer–Sontag Monotonicity in Reaction Coordinates

If every species of a reaction network takes part in at most two reactions and the signed reaction graph is consistent, the dynamics written in reaction coordinates is monotone for an orthant order under every monotone kinetics, which yields generic convergence to equilibria under irreducibility and boundedness.

Consider species $X_1,\dots,X_n$, reactions $j=1,\dots,\nu$, and a stoichiometric matrix $\Gamma\in\mathbb{R}^{n\times\nu}$, where no species appears on both sides of a reaction, so $\Gamma_{ij}<0$ marks a reactant and $\Gamma_{ij}>0$ a product of reaction $j$. Admissible kinetics are $C^1$ maps $R=(R_1,\dots,R_\nu)$ on $\mathbb{R}^n_{\ge 0}$ such that $\partial R_j/\partial x_i\ge 0$ if $\Gamma_{ij}<0$, $\partial R_j/\partial x_i\le 0$ if $\Gamma_{ij}>0$ (with equality for irreversible reactions), and $\partial R_j/\partial x_i=0$ if $\Gamma_{ij}=0$; the dynamics is $\dot x=\Gamma R(x)$, with $\mathbb{R}^n_{\ge 0}$ forward invariant. For $x_0\in\mathbb{R}^n_{\ge 0}$ the reaction-coordinate system on the convex set $D_{x_0}=\{\xi\in\mathbb{R}^\nu:x_0+\Gamma\xi\ge 0\}$ is

$$
\dot\xi=R(x_0+\Gamma\xi),
$$

and $x(t)=x_0+\Gamma\xi(t)$ then solves $\dot x=\Gamma R(x)$. The R-graph has the reactions as vertices and, for each species $X_i$ and each pair $j\neq k$ with $\Gamma_{ij}\Gamma_{ik}\neq 0$, an edge between $j$ and $k$ with sign $-\mathrm{sign}(\Gamma_{ij}\Gamma_{ik})$. It is consistent if every cycle, including a cycle of two parallel edges, has an even number of negative edges.

**Theorem.** Suppose each row of $\Gamma$ has at most two nonzero entries and the R-graph is consistent. Then there is $\epsilon\in\{-1,1\}^\nu$, depending only on the R-graph, such that for every admissible kinetics and every $x_0$ the reaction-coordinate system is monotone for the orthant order $\xi\le_\epsilon\xi'\iff\epsilon_j(\xi'_j-\xi_j)\ge 0$ for all $j$: if $\xi(0)\le_\epsilon\xi'(0)$ then $\xi(t)\le_\epsilon\xi'(t)$ for all $t\ge 0$ in the common interval of existence. If moreover the Jacobian $DR(x_0+\Gamma\xi)\,\Gamma$ is irreducible at every interior point of $D_{x_0}$ and every forward trajectory in $D_{x_0}$ has compact closure in $D_{x_0}$, then the set of initial conditions whose $\omega$-limit set consists of equilibria contains an open dense subset of $D_{x_0}$; for the corresponding concentrations $x(t)=x_0+\Gamma\xi(t)$, the $\omega$-limit set consists of equilibria of $\dot x=\Gamma R(x)$.

## Context

Monotone systems theory gives strong convergence results but chemical networks are rarely monotone in concentrations; passing to reaction extents and reading the sign structure off a graph extends these tools to a large class of networks independently of kinetic details.

## Depends on

None.

## Proof depends on

None.

## Expansion

The Jacobian of the reaction-coordinate system has off-diagonal entries $J_{jk}=\sum_i(\partial R_j/\partial x_i)\Gamma_{ik}$; when each species lies in at most two reactions, the only terms with $j\neq k$ come from species shared by $j$ and $k$, and each such term has the sign $-\mathrm{sign}(\Gamma_{ij}\Gamma_{ik})$ of the corresponding R-graph edge or vanishes. Consistency is Harary's balance condition, so the vertices split into two classes with all positive edges inside classes and all negative edges between them; taking $\epsilon_j=\pm 1$ by class makes $\epsilon_j\epsilon_kJ_{jk}\ge 0$, the Kamke condition, and the Kamke–Müller comparison theorem on the convex domain gives monotonicity. Under irreducibility the flow is strongly monotone, and Hirsch's generic convergence theorem for strongly monotone flows with compact orbit closures gives the final claim. Needed sub-lemmas: Harary's characterization of balanced signed graphs, the Kamke–Müller theorem for orthant orders on convex domains, and Hirsch's generic quasi-convergence theorem.

## Sources

- D. Angeli, P. De Leenheer and E. D. Sontag, Graph-theoretic characterizations of monotonicity of chemical networks in reaction coordinates, J. Math. Biol. 61 (2010) 581–616, [doi:10.1007/s00285-009-0309-0](https://doi.org/10.1007/s00285-009-0309-0)
