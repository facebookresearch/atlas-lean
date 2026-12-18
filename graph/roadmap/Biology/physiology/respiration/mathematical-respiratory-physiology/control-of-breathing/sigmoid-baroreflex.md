# Sigmoid Baroreflex

Sigmoidal baroreflex `1 / (1 + exp (γ * (V_c * R_s / T_L - δ))) - 1 / 2`, where
`V_c * R_s / T_L` is the mean arterial pressure (taken as 0 when `T_L = 0`): Eq. (4) of Ben-Tal,
Shamailov and Paton (2014) with `k₃ = 1/2`, the value of their Table 3.
