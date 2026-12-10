# Linear predictor of a pair of loci at a spatial distance

For loci `i`, `j` with features
`F` at spatial distance `d`, the value
`β₀ + β₁ log d + βenz log (e i e j) + βgcc log (g i g j) + βmap log (m i m j)`. It is defined for
every real `d`; at `d = 0` Lean's `log 0 = 0` makes the distance term `0`.

## Sources

- M. Hu, K. Deng, Z. Qin, J. Dixon, S. Selvaraj, J. Fang, B. Ren and J. S. Liu, "Bayesian inference of spatial organizations of chromosomes", PLoS Computational Biology 9 (2013) e1002893, Methods, "The BACH algorithm", the Poisson model display.
