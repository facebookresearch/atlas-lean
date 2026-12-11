# Organ Rate

Perfusion-limited organ rate: the time derivative of the tissue concentration `Ci` in an
organ of volume `V`, blood flow `Q`, tissue-to-blood partition coefficient `Kp`, intrinsic
clearance `CLint` and unbound blood fraction `fu`, at blood concentration `Cb`, namely
`(Q * (Cb - Ci / Kp) - fu * CLint * (Ci / Kp)) / V`. Under well-stirred (perfusion-limited)
tissue equilibration the venous effluent leaving the organ has concentration `Ci / Kp`, so
`Q * (Cb - Ci / Kp)` is the net convective uptake and `fu * CLint * (Ci / Kp)` the intrinsic
elimination; in the model `V > 0`, so this is the source balance
`V * dCi/dt = Q * (Cb - Ci / Kp) - fu * CLint * (Ci / Kp)` divided by `V`.
