# Is Saturation

A Lipschitz saturation of `law` with positive cutoffs and cap. Each class must have room
in the box to exceed both cutoffs. On the box we clip the raw rate symmetrically at a moving
bound: the least of `cap`, a positive multiple of the smaller excess over the two cutoffs
(positive part), and a positive multiple of infection pressure. The slopes are fixed per class.
In the interior with positive pressure it preserves the sign of every nonzero rate and agrees
with the raw rate whenever its magnitude is within the moving bound.
