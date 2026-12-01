# Muscle redundancy problem with implicit contraction dynamics

The **muscle redundancy problem** estimates the forces of $M$ muscles spanning $K$ joints. The forces must reproduce
given inverse-dynamics joint torques $T_{\mathrm{ID}k}(t)$, $k = 1, \dots, K$, over $[t_0, t_f]$. With moment arms
$d_{mk}$ and an ideal torque actuator of strength $T_{\max}$ at each joint, the torques give the path constraints

$$T_{\mathrm{ID}k} = \sum_{m=1}^{M} d_{mk} F_{\mathrm{T}m} + e_{\mathrm{T}k} T_{\max}, \qquad k = 1, \dots, K .$$

The controls are the muscle excitations $0 \le e_m \le 1$ and the actuator inputs $-1 \le e_{\mathrm{T}k} \le 1$. They
minimize

$$\int_{t_0}^{t_f} \Bigl( \sum_{m=1}^{M} e_m^2 + w \sum_{k=1}^{K} e_{\mathrm{T}k}^2 \Bigr) \, dt$$

for a weight $w > 0$ that penalizes the ideal actuators.

Each muscle has first-order activation dynamics from $e$ to its activation $a$ and Hill-type contraction dynamics. The
activation law, the force curves $f_{\mathrm{t}}$, $f_{\mathrm{act}}$, $f_{\mathrm{v}}$, $f_{\mathrm{pas}}$ and the functions $f_1, \dots, f_4$
below are supplied inputs of the problem. The
tendon force is $F_{\mathrm{T}} = F_{\mathrm{M}}^0 f_{\mathrm{t}}(\tilde l_{\mathrm{T}})$. The muscle force is
$F_{\mathrm{M}} = F_{\mathrm{M}}^0 \bigl[ a f_{\mathrm{act}}(\tilde l_{\mathrm{M}}) f_{\mathrm{v}}(\tilde v_{\mathrm{M}}) + f_{\mathrm{pas}}(\tilde l_{\mathrm{M}}) \bigr]$.
The geometry is $l_{\mathrm{MT}} = l_{\mathrm{T}} + l_{\mathrm{M}} \cos\alpha$ and
$l_{\mathrm{M}} \sin\alpha = l_{\mathrm{M}}^0 \sin\alpha_0$, and the balance is
$F_{\mathrm{T}} = F_{\mathrm{M}} \cos\alpha$. These five relations link $F_{\mathrm{T}}$, $F_{\mathrm{M}}$, $l_{\mathrm{T}}$,
$l_{\mathrm{M}}$ and $\alpha$ to $a$ and $l_{\mathrm{MT}}$, with dynamics through the dependence of $F_{\mathrm{M}}$ on the fibre
velocity; this page does not claim that they have a unique solution. The constants $l_{\mathrm{T}}^s$, $l_{\mathrm{M}}^0$,
$v_{\mathrm{M}}^{\max}$ and $F_{\mathrm{M}}^0$ are positive, and the normalizations are $\tilde l_{\mathrm{T}} = l_{\mathrm{T}} / l_{\mathrm{T}}^s$,
$\tilde l_{\mathrm{M}} = l_{\mathrm{M}} / l_{\mathrm{M}}^0$, $\tilde v_{\mathrm{M}} = v_{\mathrm{M}} / v_{\mathrm{M}}^{\max}$
and $\tilde F_{\mathrm{T}} = F_{\mathrm{T}} / F_{\mathrm{M}}^0$.

The contraction dynamics can be imposed in four ways:

1. Explicitly, with state $\tilde F_{\mathrm{T}}$: $d\tilde F_{\mathrm{T}}/dt = f_1(a, \tilde F_{\mathrm{T}})$.
2. Explicitly, with state $\tilde l_{\mathrm{M}}$: $d\tilde l_{\mathrm{M}}/dt = f_2(a, \tilde l_{\mathrm{M}})$.
3. Implicitly, with state $\tilde F_{\mathrm{T}}$ and an extra control $u_{\mathrm{F}}$:
    $d\tilde F_{\mathrm{T}}/dt = s_{\mathrm{F}} u_{\mathrm{F}}$ for a scaling $s_{\mathrm{F}} > 0$, with the Hill model imposed as
    the path constraint $f_3(a, \tilde F_{\mathrm{T}}, u_{\mathrm{F}}) = 0$.
4. Implicitly, with state $\tilde l_{\mathrm{M}}$ and an extra control $u_{\mathrm{v}}$, the normalized fibre velocity:
    $d\tilde l_{\mathrm{M}}/dt = (v_{\mathrm{M}}^{\max} / l_{\mathrm{M}}^0) \, u_{\mathrm{v}}$, with the path constraint
    $f_4(a, \tilde l_{\mathrm{M}}, u_{\mathrm{v}}) = 0$.

The explicit forms $f_1$ and $f_2$ divide by the activation, so they are defined only for $a > 0$; the implicit forms
do not divide by it. The implicit formulations have bounds on the extra controls. This page states the objective and
the constraints of each formulation only. It makes no claim that an optimum is attained, and none about how the four
formulations compare.

## Depends on

## Proof depends on

## Sources

- F. De Groote, A. L. Kinney, A. V. Rao and B. J. Fregly, "Evaluation of direct collocation optimal control problem formulations for solving the muscle redundancy problem", *Annals of Biomedical Engineering* 44 (2016), 2922–2936, <https://doi.org/10.1007/s10439-016-1591-9>. Read in the open-access published version in PubMed Central (PMC5043004), in its JATS with the equations as MathML:
    - section "Muscle–Tendon Dynamics", equations (1)–(7);
    - section "Problem Formulations and Solution Method": the cost (8), the bounds (9)–(10), the path constraint (11), the four formulations (12)–(17).

    The explicit expressions of $f_1, \dots, f_4$ and of the force curves are in that article's online supplement, which was not read; this page treats them as supplied inputs. The source's numerical findings on convergence and computation time are not stated.
