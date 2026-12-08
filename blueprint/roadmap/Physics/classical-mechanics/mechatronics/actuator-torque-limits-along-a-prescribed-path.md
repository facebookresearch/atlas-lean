# Joint torque limits as intervals of path acceleration

At a given position and speed on a joint path, each actuator restricts path acceleration. The allowable accelerations satisfy every actuator constraint. The path and its path derivative are differentiable at the given position, the path speed is nonnegative, and each actuator's torque bounds are ordered. Joint torque is affine in the path acceleration, so each actuator's admissible accelerations form a closed interval from its torque bounds, or, when its path-acceleration coefficient vanishes, all accelerations if the remaining torque satisfies the bounds and none otherwise. The feasible accelerations are the intersection of the actuator sets.

## Expansion

Statement prerequisites:

- [Manipulator equations and forward dynamics](../robot-dynamics-and-control/the-forward-dynamics-of-a-robot-as-a-control-affine-state-space-system.md). Here the velocity term is restricted to the quadratic inertial term; there is no viscous or dry friction term.

Proof prerequisites:

Only differentiation of the composed path and scalar inequalities are needed beyond the stated dynamics.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control* (Cambridge University Press, 2017), [§9.4, Time-Optimal Time Scaling](https://modernrobotics.northwestern.edu/nu-gm-book-resource/9-4-time-optimal-time-scaling-part-1-of-3/). The zero-coefficient case follows by testing the source's torque inequality without dividing by the coefficient.
