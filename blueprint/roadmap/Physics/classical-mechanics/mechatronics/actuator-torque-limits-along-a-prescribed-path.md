# Joint torque limits as intervals of path acceleration

At a given position and speed on a joint path, each actuator restricts path acceleration. The allowable accelerations satisfy every actuator constraint.

## Model

Let $q=p(s)$ be a twice continuously differentiable joint path in $\mathbb R^n$ for $0\leq s\leq1$. Suppose the required torque of the frictionless rigid manipulator is $M(q)\ddot q+H(q,\dot q)+g(q)$, where $M(q)$ is positive definite and $H(q,\cdot)$ is a vector of homogeneous quadratic forms in velocity. Fix an interior path position $s$ and forward path speed $v\geq0$. Write

$$
m=M(p)p',\qquad d=\big(M(p)p''+H(p,p')\big)v^2+g(p)
$$

with $p,p',p''$ evaluated at $s$. For finite inclusive actuator limits $\ell_i\leq u_i$ at this position and speed, the path accelerations $a$ that meet all torque limits are **exactly** the intersection of these sets, one for each joint:

- If $m_i>0$, take $[(\ell_i-d_i)/m_i,(u_i-d_i)/m_i]$.
- If $m_i<0$, take $[(u_i-d_i)/m_i,(\ell_i-d_i)/m_i]$.
- If $m_i=0$, take all of $\mathbb R$ when $\ell_i\leq d_i\leq u_i$, and the empty set otherwise.

**Derivation.** The chain rule gives $\dot q=p'v$ and $\ddot q=p'a+p''v^2$. Quadratic homogeneity then gives $\tau=ma+d$. Solving each scalar double inequality and intersecting proves the criterion. It tests torque feasibility at this state, not the existence of a complete path traversal or a minimum-time trajectory. At a stop, maintaining forward motion can impose a separate kinematic restriction.

## Depends on

- [Manipulator equations and forward dynamics](../robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md). Here the velocity term is restricted to the quadratic inertial term; there is no viscous or dry friction term.

## Proof depends on

Only differentiation of the composed path and scalar inequalities are needed beyond the stated dynamics.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control* (Cambridge University Press, 2017), [§9.4, Time-Optimal Time Scaling](https://modernrobotics.northwestern.edu/nu-gm-book-resource/9-4-time-optimal-time-scaling-part-1-of-3/). The zero-coefficient case follows by testing the source's torque inequality without dividing by the coefficient.
