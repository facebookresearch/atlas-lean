# Response

The step-response formula with decay rate `a` and damped angular frequency `b`:
`1 - exp (-a * t) * (cos (b * t) + (a / b) * sin (b * t))`. At `b = 0`, totalized division
gives `1 - exp (-a * t)`, not the critically damped formula `1 - exp (-a * t) * (1 + a * t)`
in general.
