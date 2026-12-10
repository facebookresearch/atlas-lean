# Cont Grid Virtual Law

For `γ ≥ 1`, the family of virtual-value laws of the grid buyers `i ≤ contGridLast n`:
buyer `i` has `triangularVirtualLaw (contGridTriParam hγ n i)`. These are marginals only; the
joint law used in `contGridVirtualCDF_eq_joint` is their product `Measure.pi`.
