# Periodic steady-state concentration profile

In a linear one-compartment periodic
bolus schedule with volume `V`, elimination rate `k`, dosing interval `τ` and maintenance
bolus dose `D`, the steady-state concentration over a dosing cycle `u ∈ [0, τ)` is
`Css(u) = (D / V) / (1 - e^{-kτ}) e^{-ku}`, from the steady-state post-dose limit
(`MathlibExt.Biology.Biophysics.CompartmentKinetics.DoseSteadyState.post_dose_tendsto`)
and steady-state trough (`...trough_tendsto`).

## Sources

- M. Rowland and T. N. Tozer, *Clinical Pharmacokinetics and Pharmacodynamics*, 4th ed. (2011), Chapter 11, <https://www.worldcat.org/oclc/641536410>; M. Gibaldi and D. Perrier, *Pharmacokinetics*, 2nd ed. (1982), Chapter 3, <https://www.worldcat.org/oclc/8430431>.
