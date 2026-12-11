# The founding of colonies is binomial

If $y_A + y_a > 0$ and $q = y_a/(y_A + y_a)$ is
the fraction of drones that carry $a$, the rate $\binom{n}{m} x_G y_A^{n-m} y_a^m$ at which
gynes of genotype $G$ found $G,m$ colonies is $x_G (y_A + y_a)^n$ times the mass that the
binomial law $\mathrm{Bin}(n, q)$ (`binomialProbMeasure n q`) gives to $m$: that is,
`colonyField n c x y X (G, m)` equals $x_G (y_A + y_a)^n$ times that mass, minus
`deathRate n c x y * X (G, m)`.

## Sources

- J. W. Olejarz, B. Allen, C. Veller and M. A. Nowak, *The evolution of non-reproductive workers in insect colonies with haplodiploid genetics*, eLife 4 (2015) e08918, Materials and methods, "Description of the model", Eq. (5) and the remark that the binomial coefficient counts the orders in which a female can mate with $m$ males carrying $a$ out of $n$ matings, stated there for numbers of gynes and drones; the binomial reading is derived here, for all real $c$, $x$ and $X$ and drone numbers with $y_A + y_a > 0$ and $y_a/(y_A + y_a) \in [0, 1]$.
