# Jeans instability

Jeans instability for a uniform static barotropic medium with positive gravitational
constant `G`, background density `ρ₀` and sound speed `cₛ`. For a nonzero real wavevector `k` and
nonzero complex density amplitude `C`, velocity and potential amplitudes solving the linearized
Euler–Poisson system exist exactly when `ω² = cₛ² ‖k‖² - 4πGρ₀`, including `ω = 0`. Every solution
has `P = -4πGC / ‖k‖²`; when `ω ≠ 0`, its velocity is `ωC k / (ρ₀ ‖k‖²)`.

Set `kJ = sqrt (4πGρ₀) / cₛ`. Above `kJ` the two real frequencies give periodic density modes
with constant magnitude. Below `kJ` there is a growing mode with frequency `iγ`, where
`γ = sqrt (4πGρ₀ - cₛ² ‖k‖²) > 0`, and temporal factor `exp (γt)`. Equivalently the wavelength
`2π / ‖k‖` exceeds the Jeans length `lambdaJ = 2π / kJ = sqrt (πcₛ² / (Gρ₀))`. The Jeans mass in the
convention `MJ = (4/3)πρ₀lambdaJ³` equals `(4/3)πρ₀ (πcₛ² / (Gρ₀))^(3/2)`, with real exponent.

The Jeans swindle discards the background potential: a zero background potential is inconsistent
with the background Poisson equation when `ρ₀ ≠ 0`. Only the perturbation Poisson equation is
imposed here. The plane waves are smooth, so their ordinary derivatives express the PDEs.

## Sources

- MIT OpenCourseWare, *8.902 Astrophysics II*, Fall 2004, lecture notes, Section 1.12, “Stability: Jeans mass and spiral structure”, Eqs. (1.174)–(1.186). https://ocw.mit.edu/courses/8-902-astrophysics-ii-fall-2004/
