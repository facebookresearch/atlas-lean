# The horizon value is the normalized discounted sum of period expectations:

`horizonValue T h = (1 - δ) * ∑_{t < T} δ ^ t * E[u_i(a_t) | h]`, for every real `δ`.
