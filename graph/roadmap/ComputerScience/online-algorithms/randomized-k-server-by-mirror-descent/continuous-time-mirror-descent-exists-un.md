# Existence and conditional uniqueness of continuous-time mirror descent

A continuous
cost on nonnegative time and a twice differentiable, strongly convex regularizer on a compact
convex set, with continuous inverse Hessian, admit an absolutely continuous trajectory from
each initial point, satisfying `∇²Φ(x(t)) ẋ(t) ∈ -c(t) - N_K(x(t))` almost everywhere.
If the Hessian is Lipschitz on the set and the cost is locally Lipschitz on nonnegative time,
the trajectory is unique there.

The regularizer is represented by an ambient extension: both Fréchet derivatives exist at
every point of `K`, including its boundary. Strong convexity is expressed by the equivalent
Bregman lower bound with positive modulus `α`. The inverse is explicitly two-sided; no
totalized inverse is used. Absolute continuity means absolute continuity on every bounded
time interval. Membership of `x₀` supplies nonemptiness, and uniqueness compares only
nonnegative times.

## Sources

- S. Bubeck, M. B. Cohen, Y. T. Lee, J. R. Lee and A. Mądry, *k-Server via Multiscale Entropic Regularization*, STOC (2018), arXiv:1711.01085; S. Bubeck, M. B. Cohen, J. R. Lee and Y. T. Lee, *Metrical Task Systems on Trees via Mirror Descent and Unfair Gluing*, SODA (2019), SIAM Journal on Computing 50(3) (2021), arXiv:1807.04404.
