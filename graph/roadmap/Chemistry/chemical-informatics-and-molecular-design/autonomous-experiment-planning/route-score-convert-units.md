# Route Score convert units

Convert numerical time, money, mass and amount by factors `τ`, `d`, `m`, `q`.
Hourly rates then convert by `d/τ`, prices by `d/q`, molar masses by `m/q`, and target by `q`.
The score converts by `τ*d*m/q`: its unit is time × money × mass per amount. The identity
assumes positive `τ`, `d`, `q` but allows any real entries and `m`; a mass-unit conversion has
`m > 0`.
