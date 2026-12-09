# Pure Birth Offspring

`n` independent offspring counts on `{1, 2, …}`, each taking the value `m` with probability
`p (1 - p)^(m - 1)`: Mathlib's `geometricMeasure` counts failures before success, so each coordinate
is shifted by one.
