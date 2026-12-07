# Satisfies Balances

The compliant-tubule flow balances on `[0, L₀]` and chloride balance on `[0, L]`,
with spatial derivatives taken within those intervals. `Tube.gradient` is the constitutive
interface used by `poiseuille_series_pump_power`; the finite-series theorem does not assert
these time-dependent balances. The pressure derivative is of the constitutive radius law.
