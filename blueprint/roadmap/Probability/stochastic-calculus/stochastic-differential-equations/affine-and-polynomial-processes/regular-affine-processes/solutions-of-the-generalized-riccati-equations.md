# Solutions of the generalized Riccati equations

Let $(a, \alpha, b, \beta, c, \gamma, m, \mu)$ be [admissible parameters](admissible-parameters-of-an-affine-process.md) on $D = \mathbb{R}_+^m \times \mathbb{R}^n$, and let $F$, $R^Y = (R^Y_1, \dots, R^Y_m)$ and
$R^Z(u) = \beta_Zw$ be the functions of $u = (v, w) \in \mathcal U = \mathbb{C}_-^m \times i\mathbb{R}^n$ given by these parameters as in the
[admissible form of the functional characteristics](admissible-form-of-the-functional-characteristics.md), with $R = (R^Y, R^Z)$. Let $\mathcal U^\circ = \mathbb{C}_{--}^m \times i\mathbb{R}^n$,
where $\mathbb{C}_{--} = \{\zeta : \mathrm{Re}\,\zeta < 0\}$. Then for every $u \in \mathcal U^\circ$ there is a unique pair of continuously differentiable maps $\Phi(\cdot, u) : \mathbb{R}_+ \to \mathbb{C}$ and
$\Psi(\cdot, u) : \mathbb{R}_+ \to \mathbb{C}^d$ with

$$
\partial_t\Phi(t, u) = F(\Psi(t, u)),\quad \Phi(0, u) = 0,\qquad \partial_t\Psi(t, u) = R(\Psi(t, u)),\quad \Psi(0, u) = u,
$$

and $\mathrm{Re}\,\Phi(t, u) \le 0$ and $\Psi(t, u) \in \mathcal U^\circ$ for all $t \ge 0$; moreover $\Phi$ and $\Psi$ are continuous on $\mathbb{R}_+ \times \mathcal U^\circ$. Equivalently $\Psi_Z(t, u) = e^{\beta_Zt}w$ and
$\partial_t\Psi_Y(t, u) = R^Y(\Psi_Y(t, u), e^{\beta_Zt}w)$ with $\Psi_Y(0, u) = v$, and $\Phi(t, u) = \int_0^tF(\Psi(s, u))\,ds$.

## Depends on

- [Admissible parameters of an affine process](admissible-parameters-of-an-affine-process.md)
- [Admissible form of the functional characteristics of a regular affine process](admissible-form-of-the-functional-characteristics.md)

## Proof depends on

None among the pages here.

## Proof outline

The source proves this as Proposition 6.1. A proof must establish, as pages of their own or derived arguments:

- Lemma 5.3: $R^Y$ is analytic in $v$ on $\mathbb{C}_{--}^m$ with derivatives jointly continuous on $\mathbb{R} \times \mathcal U^\circ$, so that the vector field $(t, v) \mapsto R^Y(v, e^{\beta_Zt}w)$ is locally
  Lipschitz in $v$, uniformly in $(t, w)$ on compact sets, and the local existence and uniqueness of solutions of ordinary differential equations applies;
- that the maximal solution in $\mathbb{C}_{--}^m$ lives for all time, by the source's Lemmas 6.2 and 6.3 (estimates of $\mathrm{Re}\,R^Y_i$ on the boundary and growth bounds);
- continuity of the solution in $(t, u)$ and $\mathrm{Re}\,\Phi \le 0$.

## Expansion

- Add planned pages for the intermediate proof steps noted in the proof outline or proof notes above, and link them under `## Proof depends on`.

## Sources

- D. Duffie, D. Filipović and W. Schachermayer, "Affine processes and applications in finance", *Annals of Applied Probability* 13(3):984–1053, 2003, <https://doi.org/10.1214/aoap/1060202833>, Section 6, (6.1)–(6.5) and Proposition 6.1. Read in the publisher's open-access copy (Project Euclid).
