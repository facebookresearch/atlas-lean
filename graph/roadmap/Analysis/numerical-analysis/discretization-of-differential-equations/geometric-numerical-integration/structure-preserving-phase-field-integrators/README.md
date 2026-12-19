# Structure-preserving phase-field integrators

Time-stepping schemes for phase-field gradient flows preserving discrete energy laws and maximum bounds without severe step-size barriers: Eyre convex splitting, stabilized ETD1 and ETD-RK2, Du–Ju–Li–Qiao discrete MBP theory, and SAV schemes.

Temporal error analysis connects to Mathlib's discrete Gronwall inequality ([`discrete_gronwall`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/ODE/DiscreteGronwall.lean#L80 "discrete_gronwall")) alongside existing one-step and finite-difference stability pages.

- [Eyre convex-splitting unconditional energy stability](eyre-convex-splitting-energy-stability.md)
- [Stabilized exponential time differencing schemes for semilinear parabolic PDEs](stabilized-etd-schemes-for-semilinear-parabolic-pdes.md)
- [Du–Ju–Li–Qiao abstract discrete maximum bound principle for ETD schemes](du-ju-li-qiao-abstract-discrete-mbp-etd.md)
- [Energy stability and boundedness of stabilized ETD schemes for Allen–Cahn](stabilized-etd-energy-stability-for-allen-cahn.md)
- [Scalar Auxiliary Variable (SAV) reformulation of gradient flows](scalar-auxiliary-variable-sav-reformulation.md)
- [SAV-BDF1 unconditional modified energy stability](sav-bdf1-unconditional-energy-stability.md)
- [SAV Crank–Nicolson and SAV-BDF2 unconditional energy stability](sav-crank-nicolson-and-bdf2-energy-stability.md)
- [Uniform $H^1$ and $H^2$ bounds for the SAV-BDF1 scheme](sav-bdf1-uniform-h1-and-h2-bounds.md)
- [First-order error estimates for the SAV-BDF1 scheme](sav-bdf1-first-order-error-estimates.md)

## Related topics

- [Phase-field gradient flows](../../../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/diffusive-energy/phase-field-gradient-flows/README.md)
- [Stability of finite-difference schemes](../../finite-difference-and-finite-volume-schemes/stability-of-finite-difference-schemes/README.md)
