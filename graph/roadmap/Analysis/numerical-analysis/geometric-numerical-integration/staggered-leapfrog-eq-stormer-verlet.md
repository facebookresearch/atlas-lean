# Staggered form of consecutive Verlet steps

If `z₁` is the ordinary Verlet
successor of `z`, then taking the incoming half-step velocity from the step out of `z`
and applying a staggered leapfrog step at `z₁.1` yields the next position and the next
half-step velocity. This joins the two half kicks at `z₁.1` into one full kick.
