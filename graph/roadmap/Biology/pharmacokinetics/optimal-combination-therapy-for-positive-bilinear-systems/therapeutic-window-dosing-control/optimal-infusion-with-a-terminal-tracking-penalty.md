# Optimal infusion with a terminal tracking penalty

Fix $T,k,V,q,r>0$, $q_T\ge 0$, a target concentration $C_{\mathrm{target}}>0$ and an initial concentration $C_0\ge 0$. Allow all real controls $u\in L^2([0,T];\mathbb R)$, identified up to equality almost everywhere. For the supply $u/V$, let $C$ be the Carathéodory solution on $[0,T]$: it is absolutely continuous, satisfies $C(0)=C_0$ and has $C'=-kC+u/V$ almost everywhere. The objective is

$$J(u)=\frac{q_T}{2}\bigl(C(T)-C_{\mathrm{target}}\bigr)^2+\frac12\int_0^T\bigl(q(C(t)-C_{\mathrm{target}})^2+r u(t)^2\bigr)\,dt.$$

Let $P$ be the solution given by [Hamiltonian formula for the scalar Riccati equation in one-compartment control](scalar-riccati-equation-for-one-compartment-control.md) for these parameters. The goal is to show that $J$ has a unique global minimizer in $L^2([0,T];\mathbb R)$ with a $C^1$ representative $u^*$ and corresponding concentration $C^*$ satisfying

$$u^*(t)=-\frac{P(t)C^*(t)+s(t)}{rV},$$

where $s$ is the unique real $C^1$ solution on $[0,T]$ of

$$s'=\left(k+\frac{P}{rV^2}\right)s+qC_{\mathrm{target}},\qquad s(T)=-q_T C_{\mathrm{target}}.$$

## Depends on

- [The space $L^p$ of a measure](../../../../MeasureTheory/lp-spaces/normed-and-ordered-structure-of-lp-spaces/lp-space-of-a-measure/lp.md): the control space has $p=2$ and Lebesgue measure on $[0,T]$.
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md): the regularity of $s$ and the feedback representative on $[0,T]$.
- [Is Solution](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-solution-2.md): the Carathéodory state with initial value $C_0$.
- [Hamiltonian formula for the scalar Riccati equation in one-compartment control](scalar-riccati-equation-for-one-compartment-control.md)

## Proof depends on

- [State and terminal maps for square-integrable inputs](one-compartment-state-and-terminal-maps.md)
- [Strong convexity of the one-compartment tracking cost](strong-convexity-of-the-tracking-cost.md)
- [Linear equations for the offset and the feedback state](linear-equations-for-shifted-tracking.md)
- [Exact cost gap for tracking with a terminal target](cost-gap-for-shifted-tracking.md)

## Expansion

Check that the cost gap singles out a unique control class rather than a unique pointwise
function. Compare the terminal offset for the shifted penalty with Theorem 38 of Sontag,
including the case $q_T=0$.

## Sources

- The existence, uniqueness and feedback formula for $L^2$ controls with the shifted terminal penalty and $s(T)=-q_T C_{\mathrm{target}}$ are derived here. Swan is background only. Sontag supplies the regulator and tracking conventions, not the extension.
- G. W. Swan, *Applications of Optimal Control Theory in Biomedicine*, Marcel Dekker (1984), Chapter 2 (linear-quadratic optimal drug infusion control) (not read; unverified), <https://www.worldcat.org/oclc/10275126>.
- E. D. Sontag, *Mathematical Control Theory: Deterministic Finite Dimensional Systems*, 2nd ed., Springer (1998), §8.2, Lemma 8.2.1, first proof, pp. 365–366, and §8.3, (8.37)–(8.41) and Theorem 38, pp. 372–374, <https://sontaglab.org/FTPDIR/sontag_mathematical_control_theory_springer98.pdf>. The square completion and tracking law there concern essentially bounded controls. The tracking theorem penalizes the terminal state rather than its deviation from a target and sets the affine adjoint term to zero at $T$.
