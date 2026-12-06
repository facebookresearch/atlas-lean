# Parameters

The parameters of the immune-status-structured SIRS model (M1) of Barbarossa and Röst
(2015): the minimal and maximal immune status `zmin < zmax`, the transmission rate `β`, the
recovery rate `γ`, the natural death rate `d`, the disease-induced death rate `dI`, the birth
rate `b(N)` as a function of the total population `N`, the waning speed `g(z)` of the immune
status and the boosting kernel `p(z, v)` (see the module docstring for how `p` is read). The
assumptions on them are `Parameters.Assumptions`.
