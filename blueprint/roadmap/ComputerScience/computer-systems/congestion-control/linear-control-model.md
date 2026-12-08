# Linear Control Model

A linear congestion-control model for `n` users and a real goal load, specified using the
existing total load and update law:

* the overload bit `feedback x` is `1` exactly when `goal < total x` and `0` otherwise;
* each user's update `linearStep aI bI aD bD goal x i` is `aI + bI * x i` when the bit is `0`
  (increase) and `aD + bD * x i` when it is `1` (decrease);
* `isTrajectory aI bI aD bD x` holds exactly when every load `x t i` is nonnegative and
  `x (t + 1) = linearStep aI bI aD bD goal (x t)` at every slot `t`, with no clipping;
* `efficientWithin ε x` holds exactly when `0 < ε` and `|total x - goal| < ε`;
* `convergesToFairness x` holds exactly when Jain's index `fairness (x t)` tends to `1`.
