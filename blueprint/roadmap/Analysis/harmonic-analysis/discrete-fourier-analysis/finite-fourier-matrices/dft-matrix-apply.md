# Entry formula of the normalized discrete Fourier matrix

For `d∈ℕ`, `s∈ℤ` and
zero-based `i,j∈Fin d`, `dftMatrix d s i j=exp(2π Complex.I s i.val j.val/d)/(√d : ℂ)`.
The integer sign is unrestricted; the formula agrees with both canonical unitary branches.
For `d=0` there are no indices at which an entry must be evaluated.
