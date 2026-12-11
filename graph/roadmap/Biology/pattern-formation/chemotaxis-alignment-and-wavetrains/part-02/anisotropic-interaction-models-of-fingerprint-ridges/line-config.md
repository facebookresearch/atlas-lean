# Line Config

The constellation of `n` parallel equidistant vertical lines at spacing `1 / n`, each
carrying `m` uniformly spaced particles: particle `j` sits at
`((j - j % m) / (n * m), (j % m) / m)`, so line `q` holds the particles with
`j / m = q` at second coordinates `r / m` for `r = 0, …, m - 1`.
