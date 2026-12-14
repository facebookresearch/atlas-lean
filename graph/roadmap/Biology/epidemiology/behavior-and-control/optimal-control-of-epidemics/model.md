# Model

A finite-group model has group sizes `N`, initial masses `S₀, I₀`, four contact coefficients
`betaUU, betaUV, betaVU, betaVV` and two removal rates `muU, muV`. In `betaUV g j`, the first
status is that of the recipient in group `g` and the second is that of the source in group `j`.
`Model.Valid` imposes normalization and local effectiveness on these data.
