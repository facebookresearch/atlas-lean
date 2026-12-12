# Continuum Virtual CDF

`continuumVirtualCDF γ x = limUnder atTop (fun n => contGridVirtualCDF γ n x)`, defined for all
real `γ` and `x`; where the finite products have no limit it is an unspecified value. For
`γ ≥ 1` and `x > 1` the limit exists and equals `exp (-Q (max x γ))`
(`tendsto_contGridVirtualCDF`, `continuumVirtualCDF_eq`).
