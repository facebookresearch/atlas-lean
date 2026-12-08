# Preconditioned Landweber

The preconditioned Landweber iterates for `A u = g` with preconditioner `P`,
step size `h`, and initial point `u₀`. Each update subtracts `h • P (A u - g)`.
