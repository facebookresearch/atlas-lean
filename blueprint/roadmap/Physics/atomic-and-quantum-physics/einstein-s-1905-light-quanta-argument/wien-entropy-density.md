# Wien Entropy Density

For positive scalar values `kB`, `h`, `α`, `ν` and real `ρ`, set `A = α * ν ^ 3` and
`φ(r) = wienEntropyDensity kB h α ν r`. Its oriented Lebesgue-integral definition is
`φ(ρ) = ∫ x in 0..ρ, -(kB / (h * ν)) * Real.log (x / A)`.
The totalized integrand is zero at `x = 0`, since `Real.log 0 = 0`.
The resulting values are `φ(0) = 0` and `φ(ρ) = -φ(|ρ|)` for `ρ < 0`, using the even real log.
