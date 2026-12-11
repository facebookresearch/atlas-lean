# Refined Value

The value at the origin after `n+1` steps on the grid with spacing
`time / (ratio * (n+1))`, sampling the initial profile pointwise. The time step is
`time / (n+1)`, so the time-to-space ratio stays fixed. On a periodic grid the states and
updates can be lifted to integer indices.
